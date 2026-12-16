# -*- coding: utf-8 -*-
"""
素材坞 · 全机素材索引
只读扫描磁盘上的图片 / 视频 / 音频 / 文档，建索引并起一个本地网页，支持分类、搜索、缩略图预览、直接打开原文件。
扫描和浏览不复制、不移动任何用户文件；删除、重命名、批量整理只在你明确确认后执行，删除进入软件待删除箱。

用法：
  python 库服务.py            有索引就开界面，没有就先扫描
  python 库服务.py scan       只扫描（增量）
  python 库服务.py scan --full 全量重扫
  python 库服务.py serve      只开界面
"""
import os
import re
import sys
import io
import json
import time
import math
import uuid
import shutil
import socket
import ssl
import base64
import hashlib
import glob
import sqlite3
import tempfile
import subprocess
import webbrowser
import threading
import urllib.request
import urllib.error
import urllib.robotparser
import ipaddress
import html as htmllib
try:
    import certifi
    _CA_BUNDLE = certifi.where()
except Exception:
    _CA_BUNDLE = ''
import xml.etree.ElementTree as ET
from html.parser import HTMLParser
from http.server import ThreadingHTTPServer, BaseHTTPRequestHandler
from urllib.parse import urlparse, parse_qs, quote, urlencode, urljoin

APP_VERSION = '2.3.0'
APP_NAME = '素材坞 ' + APP_VERSION
GUI_CTX = {'win': None, 'url': ''}

try:
    import imagesize  # 只读文件头拿宽高，比 Pillow 解码快很多；装不上就回退 Pillow
except Exception:
    imagesize = None

if getattr(sys, 'frozen', False):
    # 打包成 exe 后，数据目录跟着 exe 所在文件夹走（便携式，拷到哪台机器都能用）
    BASE = os.path.dirname(os.path.abspath(sys.executable))
else:
    BASE = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
IDX = os.path.join(BASE, '00_索引')
DB = os.path.join(IDX, 'library.db')
THUMB_DIR = os.path.join(IDX, '缩略图')
PREVIEW_DIR = os.path.join(IDX, '预览缓存')
PLAY_DIR = os.path.join(IDX, '播放缓存')
DOCVIEW_DIR = os.path.join(IDX, '文档预览')
TRASH_DIR = os.path.join(IDX, '待删除')
EXPORT_DIR = os.path.join(BASE, '_导出')
TOOLS = os.path.join(BASE, '_工具')
APP_HTML = os.path.join(TOOLS, 'app.html')

# v1.7：资源搜索的下载隔离区与预览缓存。所有网络文件先落隔离区，校验/扫描通过后才允许入库。
DISCOVER_DIR = os.path.join(IDX, '资源下载')
DISCOVER_QUAR = os.path.join(DISCOVER_DIR, '_隔离')
DISCOVER_THUMB = os.path.join(IDX, '资源预览')
# v1.8：自建资源索引。只存页面/媒体元数据，不复制文件；和公开源搜索分开存。
INDEX_DB = os.path.join(IDX, '资源索引.db')
INDEX_MAX_PAGES = 80
INDEX_MAX_ITEMS = 1200
INDEX_JOB = {'running': False, 'phase': 'idle', 'msg': '', 'progress': 0, 'source': '',
             'pages': 0, 'items': 0, 'error': '', 'started': 0}
INDEX_LOCK = threading.Lock()
DISCOVER_UA = ('Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 '
               '(KHTML, like Gecko) Chrome/124.0 Safari/537.36 AssetDock/' + APP_VERSION)
DISCOVER_MAX_DL = 200 * 1024 * 1024
DISCOVER_MAX_HTML = 6 * 1024 * 1024
DISCOVER_MAX_THUMB = 14 * 1024 * 1024
DISCOVER_JOB = {'running': False, 'phase': 'idle', 'msg': '', 'progress': 0, 'result': None,
                'error': '', 'started': 0}
DISCOVER_LOCK = threading.Lock()
ALLOW_PRIVATE = os.environ.get('ASSETDOCK_ALLOW_PRIVATE') == '1'

# 统计缓存：任何索引/标签/收藏变化都让版本号 +1，旧缓存立即失效
_DATA_VER = 0
_STATS_CACHE = {}
_DUP_CACHE = {}
_CACHE_LOCK = threading.Lock()
TRASH_DAYS = 7


def bump_data():
    """数据发生变化后调用，下一次请求重新算统计"""
    global _DATA_VER
    with _CACHE_LOCK:
        _DATA_VER += 1
        _STATS_CACHE.clear()
        _DUP_CACHE.clear()


def app_html_file():
    """界面文件：优先用旁边的 _工具\app.html（方便随时改），没有就用打包进 exe 的那份"""
    if os.path.exists(APP_HTML):
        return APP_HTML
    mei = getattr(sys, '_MEIPASS', '')
    if mei:
        p = os.path.join(mei, 'app.html')
        if os.path.exists(p):
            return p
    return APP_HTML

IMAGE_EXT = {'.jpg', '.jpeg', '.png', '.webp', '.gif', '.bmp', '.tif', '.tiff', '.svg', '.heic',
             '.heif', '.avif', '.psd', '.ico', '.jxl'}
VIDEO_EXT = {'.mp4', '.mov', '.mkv', '.webm', '.avi', '.m4v', '.flv', '.wmv', '.mpg', '.mpeg', '.ts'}
AUDIO_EXT = {'.mp3', '.wav', '.m4a', '.ogg', '.flac', '.aac', '.wma', '.opus'}
DOC_EXT = {'.pdf', '.ppt', '.pptx'}
# 浏览器内核能直接播的容器；其余（mov/mkv/avi/flv/wmv/mpg/ts）先转成 mp4
DIRECT_VIDEO = {'.mp4', '.m4v', '.webm'}

DEFAULT_SKIP = [
    '\\windows', '\\program files', '\\program files (x86)', '\\programdata',
    '\\$recycle.bin', '\\system volume information', '\\appdata\\', '\\node_modules\\',
    '\\.git\\', '\\__pycache__\\', '\\site-packages\\', '\\temp\\', '\\_iso\\',
    '\\.workbuddy\\', '\\.bak\\', '\\缩略图\\', '\\doubao\\user data\\', '\\wechat files\\',
    '\\tencent files\\', '\\cache\\', '\\cache2\\', '\\sandbox_runtime\\',
    '\\00_索引\\', '\\_工具\\py\\',
    # 常见软件的素材缓存，不是用户自己的东西
    '\\wx\\', '\\wps office\\', '\\jianyingpro\\', '\\adobe\\', '\\dingtalk\\',
    '\\dingding\\', '\\trae cn\\', '\\unity\\', '\\unityinstall\\', '\\godot\\',
    '\\deepseek\\', '\\corelibs\\', '\\zihun', '\\workbuddy\\',
    # 云盘/同步盘：目录里是占位文件，遍历或 stat 会触发客户端下载
    '\\wpsdrive\\', '\\wps cloud\\', '\\wps cloud files\\', '\\wps云盘\\',
    '\\onedrive', '\\dropbox', '\\google drive', '\\icloud drive',
    '\\baidunetdisk', '\\nutstore', '\\aliyundrive',
    # 工具/调试残留
    '\\app.asar.unpacked\\', '\\.vscode\\', '\\.cdp_open\\', '\\.shots\\',
    '\\node_modules\\', '\\.git\\',
]
DEFAULT_ROOTS = ['D:\\', 'E:\\', os.path.expanduser('~')]


def default_roots():
    """新电脑上默认扫：所有本地固定盘（C 盘只收用户目录，避免系统文件）+ 用户目录"""
    drives = []
    try:
        import ctypes
        mask = ctypes.windll.kernel32.GetLogicalDrives()
        for i in range(26):
            if mask & (1 << i):
                letter = '%s:\\' % chr(65 + i)
                if ctypes.windll.kernel32.GetDriveTypeW(letter) == 3:   # 3 = 本地固定盘
                    drives.append(letter)
    except Exception:
        drives = ['C:\\', 'D:\\', 'E:\\']
    home = os.path.expanduser('~')
    roots = []
    seen = set()
    for d in drives:
        target = home if d.lower() == 'c:\\' else d
        if target.lower() not in seen:
            seen.add(target.lower())
            roots.append(target)
    if home.lower() not in seen:
        roots.insert(0, home)
    return roots

# 分类规则：自上而下第一个命中的生效
CAT_RULES = [
    ('系统与缓存', ('\\appdata\\', '\\windows\\', '\\programdata\\', '\\node_modules\\',
                    '\\site-packages\\', '\\__pycache__\\', '\\temp\\', '\\cache')),
    ('游戏素材', ('\\小游戏\\', '\\气球\\', '\\圣火喵\\', '\\玄黄喵\\', '\\上善若水\\',
                  '\\balloon', '\\game\\art\\', '\\sprites', '\\tileset')),
    ('证照文档', ('\\资质', '\\证书', '\\发票', '\\合同', '\\报表', '\\简历', '\\备案',
                  '\\营业执照', '\\检验报告', '\\documents\\', '\\wpsdrive\\', '\\文档\\')),
    ('产品物料', ('\\产品画册', '\\产品图片', '\\详情页', '\\主图', '\\包装', '\\商品图',
                  '\\画册', '\\sku', '\\平面素材', '\\产品图')),
    ('品牌宣传', ('\\官网', '\\宣传', '\\公众号', '\\推广', '\\banner', '\\海报素材',
                  '\\朋友圈', '\\推文')),
    ('茶饮工作', ('\\顺然素材\\', '\\烘焙素材\\', '\\茶饮', '\\巢铺\\', '\\卡旺卡\\',
                  '\\产品应用', '\\配方')),
    ('电商视频', ('\\电商视频\\', '\\视频成片\\', '\\成片\\')),
    ('截图', ('\\截图\\', '\\screenshots\\', '\\screen shot', '\\screenshot', '\\验收截图')),
    ('聊天图片', ('\\微信图片', '\\mmexport', '\\qq图片', '\\wechat image')),
    ('实拍照片', ('\\照片\\', '\\相片', '\\摄影\\', '\\实拍', '\\dcim\\', '\\camera\\', '\\相机')),
    ('表情包', ('\\表情', 'sticker', '\\贴纸', '\\九宫格', '\\合图', 'emoji')),
    ('壁纸', ('\\壁纸\\', '\\wallpaper', '\\backgrounds')),
    ('设计稿', ('\\设计', '\\主视觉', '\\封面', '\\logo', '\\poster', '\\kv')),
    ('下载', ('\\downloads\\', '\\下载\\', '\\桌面\\', '\\desktop\\')),
    ('素材整理', ('\\素材\\', '\\图集\\', '\\参考\\', '\\美术\\', '\\art\\')),
]


def media_of(ext):
    e = ext.lower()
    if e in IMAGE_EXT:
        return '图片'
    if e in VIDEO_EXT:
        return '视频'
    if e in AUDIO_EXT:
        return '音频'
    if e in DOC_EXT:
        return '文档'
    return None


DOC_ONLY_HINTS = ('\\documents\\', '\\wpsdrive\\')


def guess_cat(path, media):
    low = path.lower()
    for cat, hints in CAT_RULES:
        for h in hints:
            if h in low:
                # Documents/WPSDrive 是“文档目录”，不能把里面的视频、图片也归成证照文档。
                # 资质/证书/合同这些关键词仍然允许图片扫描件命中。
                if h in DOC_ONLY_HINTS and media != '文档':
                    continue
                return cat
    if media == '视频':
        return '视频'
    if media == '文档':
        return '文档'
    return '其他'


PROJECTS = [
    ('气球冲冲冲', ('\\气球\\', '\\balloon')),
    ('圣火喵', ('\\圣火喵\\',)),
    ('玄黄喵', ('\\玄黄喵\\',)),
    ('上善若水', ('\\上善若水\\',)),
]
ING_PREFIX = [('t_', '茶叶'), ('s_', '糖蜜'), ('f_', '水果'), ('p_', '辅料'), ('c_', '咖啡'), ('m_', '牛乳')]


def sub_of(path, media):
    """在分类下面再细分一层：项目内按部件/道具/界面分，视频按用途分"""
    low = path.lower()
    name = os.path.basename(low)

    if media == '视频':
        if '录屏' in low or 'screen' in low or 'recording' in low:
            return '录屏'
        if '宣传' in low or '广告' in low or 'tvc' in low:
            return '宣传片'
        if '动画' in low or 'anim' in low:
            return '动画'
        if '微信' in low or 'mmexport' in low:
            return '微信视频'
        return ''

    proj = ''
    tail = low
    for label, hints in PROJECTS:
        for h in hints:
            i = low.find(h)
            if i >= 0:
                proj = label
                tail = low[i + len(h):]  # 项目根目录之后的相对路径，避免根目录名本身占掉细分
                break
        if proj:
            break
    if not proj:
        return ''

    if proj == '玄黄喵':
        if 'ingredients' in tail:
            for pre, label in ING_PREFIX:
                if name.startswith(pre):
                    return label
            return '原料'
        for key, label in (('guests', '客人'), ('cup_parts', '杯具'), ('props', '道具'),
                           ('interior', '场景'), ('scene', '场景'), ('\\ui\\', '界面')):
            if '\\' + key + '\\' in tail:
                return label
        if 'gpt' in tail:
            return 'AI生图'
        return ''

    if proj == '气球冲冲冲':
        for key, label in (('背景', '背景'), ('平台', '平台'), ('装饰', '装饰'), ('道具', '道具'),
                           ('障碍', '障碍'), ('皮肤', '皮肤'), ('气球', '气球'), ('\\ui\\', '界面')):
            if '\\' + key + '\\' in tail:
                return label
        if 'ball_pull' in name:
            return '拉拽帧'
        if 'ball_soft' in name or 'balloon_soft' in name:
            return '变形帧'
        if name.startswith('fx_') or 'airflow' in tail:
            return '特效'
        if 'gpt_image' in tail or 'generated' in tail:
            return 'AI生图'
        return ''

    if proj == '圣火喵':
        if 'concepts' in tail:
            return '原画'
        if '\\gpt\\' in tail or '\\gpt' in tail:
            return 'AI生图'
        if 'pick-icons' in tail or name.startswith('icon') or 'icon_' in name:
            return '图标'
        if 'pick-frames' in tail:
            return '截图'
        if '表情' in name:
            return '表情'
        if any(k in tail for k in ('cur_mon', 'mon_clean', 'f_mon', '\\mon')):
            return '怪物帧'
        if 'current_cat' in tail:
            return '主角帧'
        if any(k in tail for k in ('f_claw', 'f_rush', 'f_atk', '\\rush')):
            return '动作帧'
        if any(k in tail for k in ('fx', 'atk', 'claw', 'hit')):
            return '特效'
        return ''

    if proj == '上善若水':
        if '设定图' in tail:
            return '设定图'
        if '像素' in tail or '\\m9\\' in tail or '\\m10\\' in tail:
            return '像素稿'
        if name.startswith('gpt_act'):
            return '动作稿'
        for pre, label in (('p_', '主角'), ('spr_', '生灵'), ('icon_', '图标'), ('fg_', '前景')):
            if name.startswith(pre):
                return label
        if any(name.startswith(p) for p in ('hut_', 'mountain_', 'bg_', 'env_', 'strip_')):
            return '场景'
        return ''
    return ''


def location_of(path):
    d = os.path.dirname(path)
    parts = d.split(os.sep)
    if len(parts) >= 4 and parts[0].upper().startswith('C:') and parts[1].lower() == 'users':
        return os.sep.join(parts[:4])
    if len(parts) >= 2:
        return parts[0] + os.sep + parts[1]
    return d


def load_list(name, default):
    p = os.path.join(TOOLS, name)
    if not os.path.exists(p):
        return default
    out = []
    with open(p, 'r', encoding='utf-8-sig') as f:
        for line in f:
            s = line.strip()
            if s and not s.startswith('#'):
                out.append(s)
    return out or default


def ensure_dirs():
    for d in (IDX, THUMB_DIR, DISCOVER_DIR, DISCOVER_QUAR, DISCOVER_THUMB, EXPORT_DIR, DOCVIEW_DIR):
        os.makedirs(d, exist_ok=True)
    _clean_discover_quarantine()


_KEEPALIVE = {'con': None}


def _keep_wal_alive():
    """常驻一条空连接，避免每次请求关库时反复 unlink library.db-wal / -shm。

    SQLite 在"最后一个连接关闭"时会删掉 -wal 和 -shm。素材坞按请求开库关库，
    一秒内可能删好几次；万一删除动作被外部环境改写成"移入回收站"
    （本地沙箱、带误删恢复的安全软件等），回收站会被这两个小文件灌爆。
    留着一条常驻连接后，这两个文件随进程存活，整个运行期一次都不删。
    """
    if _KEEPALIVE.get('con') is not None:
        return
    try:
        con = sqlite3.connect(DB, timeout=10, check_same_thread=False)
        con.execute('PRAGMA journal_mode=WAL')
        con.execute('PRAGMA journal_size_limit=67108864')
        con.execute('PRAGMA wal_autocheckpoint=4000')
        _KEEPALIVE['con'] = con
    except Exception:
        _KEEPALIVE['con'] = None


def connect(timeout=30):
    con = sqlite3.connect(DB, timeout=timeout)
    con.execute('PRAGMA journal_mode=WAL')
    con.execute('PRAGMA synchronous=NORMAL')
    con.execute('PRAGMA temp_store=MEMORY')
    con.execute('PRAGMA cache_size=-65536')
    con.execute('PRAGMA mmap_size=268435456')
    con.execute('PRAGMA journal_size_limit=67108864')
    global _MIGRATED
    if not _MIGRATED:
        con.executescript(SCHEMA)
        cols = [r[1] for r in con.execute('PRAGMA table_info(items)')]
        extra = {
            'sub': "TEXT DEFAULT ''",
            'sha': "TEXT DEFAULT ''",
            'phash': "TEXT DEFAULT ''",
            'alpha': 'INTEGER DEFAULT 0',
            'dur': 'REAL DEFAULT 0',
            'content': "TEXT DEFAULT ''",
            'content_state': 'INTEGER DEFAULT 0',
            'hash_mtime': 'INTEGER DEFAULT 0',
            'content_mtime': 'INTEGER DEFAULT 0',
            'meta_state': 'INTEGER DEFAULT 0',
            'auto_tags': "TEXT DEFAULT ''",
            'vision_state': 'INTEGER DEFAULT 0',
            'semantic_state': 'INTEGER DEFAULT 0',
            'colors': "TEXT DEFAULT ''",
            'exported_at': 'INTEGER DEFAULT 0',
        }
        for name, ddl in extra.items():
            if name not in cols:
                con.execute('ALTER TABLE items ADD COLUMN %s %s' % (name, ddl))
        con.execute('CREATE INDEX IF NOT EXISTS idx_sub ON items(sub)')
        con.execute('CREATE INDEX IF NOT EXISTS idx_sha ON items(sha)')
        con.execute('CREATE INDEX IF NOT EXISTS idx_size ON items(size)')
        con.execute('CREATE INDEX IF NOT EXISTS idx_meta_state ON items(media, meta_state)')
        con.execute('CREATE INDEX IF NOT EXISTS idx_semantic_state ON items(media, semantic_state)')
        con.execute('CREATE TABLE IF NOT EXISTS feedback ('
                    'id INTEGER PRIMARY KEY AUTOINCREMENT, item_id INTEGER, q TEXT, verdict TEXT, ts INTEGER)')
        con.execute('CREATE INDEX IF NOT EXISTS idx_feedback ON feedback(item_id, verdict)')
        con.execute('CREATE TABLE IF NOT EXISTS collections ('
                    'id INTEGER PRIMARY KEY AUTOINCREMENT, name TEXT UNIQUE NOT NULL, '
                    'cover_id INTEGER DEFAULT 0, created_at INTEGER DEFAULT 0, updated_at INTEGER DEFAULT 0)')
        con.execute('CREATE TABLE IF NOT EXISTS collection_items ('
                    'collection_id INTEGER NOT NULL, item_id INTEGER NOT NULL, added_at INTEGER DEFAULT 0, '
                    'PRIMARY KEY(collection_id, item_id))')
        con.execute('CREATE INDEX IF NOT EXISTS idx_collection_items ON collection_items(collection_id, added_at)')
        con.execute('CREATE TABLE IF NOT EXISTS rename_log ('
                    'id INTEGER PRIMARY KEY AUTOINCREMENT, batch TEXT, item_id INTEGER, '
                    'old_path TEXT, new_path TEXT, mode TEXT, ts INTEGER)')
        con.execute('CREATE INDEX IF NOT EXISTS idx_rename_log ON rename_log(batch)')
        con.commit()
        _MIGRATED = True
    _keep_wal_alive()
    return con


_MIGRATED = False


SCHEMA = """
CREATE TABLE IF NOT EXISTS items(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  path TEXT UNIQUE NOT NULL,
  name TEXT NOT NULL,
  ext TEXT,
  media TEXT,
  size INTEGER,
  mtime INTEGER,
  loc TEXT,
  cat TEXT,
  sub TEXT DEFAULT '',
  w INTEGER,
  h INTEGER,
  sha TEXT DEFAULT '',
  phash TEXT DEFAULT '',
  alpha INTEGER DEFAULT 0,
  dur REAL DEFAULT 0,
  content TEXT DEFAULT '',
  content_state INTEGER DEFAULT 0,
  hash_mtime INTEGER DEFAULT 0,
  content_mtime INTEGER DEFAULT 0,
  meta_state INTEGER DEFAULT 0,
  auto_tags TEXT DEFAULT '',
  vision_state INTEGER DEFAULT 0,
  semantic_state INTEGER DEFAULT 0,
  colors TEXT DEFAULT '',
  exported_at INTEGER DEFAULT 0,
  seen_run INTEGER DEFAULT 0
);
CREATE INDEX IF NOT EXISTS idx_media ON items(media);
CREATE INDEX IF NOT EXISTS idx_cat ON items(cat);
CREATE INDEX IF NOT EXISTS idx_loc ON items(loc);
CREATE INDEX IF NOT EXISTS idx_name ON items(name);
CREATE INDEX IF NOT EXISTS idx_size ON items(size);

CREATE TABLE IF NOT EXISTS tags(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  name TEXT UNIQUE NOT NULL,
  color TEXT DEFAULT ''
);
CREATE TABLE IF NOT EXISTS item_tags(
  item_id INTEGER NOT NULL,
  tag_id INTEGER NOT NULL,
  PRIMARY KEY(item_id, tag_id)
);
CREATE INDEX IF NOT EXISTS idx_item_tags_tag ON item_tags(tag_id);
CREATE TABLE IF NOT EXISTS fav(
  item_id INTEGER PRIMARY KEY,
  created_at INTEGER DEFAULT 0
);
CREATE TABLE IF NOT EXISTS trash(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  item_id INTEGER,
  orig_path TEXT NOT NULL,
  trash_path TEXT NOT NULL,
  name TEXT NOT NULL,
  ext TEXT DEFAULT '',
  media TEXT DEFAULT '',
  size INTEGER DEFAULT 0,
  mtime INTEGER DEFAULT 0,
  deleted_at INTEGER DEFAULT 0,
  expire_at INTEGER DEFAULT 0,
  batch TEXT DEFAULT '',
  tags TEXT DEFAULT '',
  fav INTEGER DEFAULT 0
);
CREATE INDEX IF NOT EXISTS idx_trash_batch ON trash(batch);

CREATE TABLE IF NOT EXISTS collections(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  name TEXT UNIQUE NOT NULL,
  cover_id INTEGER DEFAULT 0,
  created_at INTEGER DEFAULT 0,
  updated_at INTEGER DEFAULT 0
);
CREATE TABLE IF NOT EXISTS collection_items(
  collection_id INTEGER NOT NULL,
  item_id INTEGER NOT NULL,
  added_at INTEGER DEFAULT 0,
  PRIMARY KEY(collection_id, item_id)
);
CREATE INDEX IF NOT EXISTS idx_collection_items ON collection_items(collection_id, added_at);
CREATE TABLE IF NOT EXISTS rename_log(
  id INTEGER PRIMARY KEY AUTOINCREMENT,
  batch TEXT,
  item_id INTEGER,
  old_path TEXT,
  new_path TEXT,
  mode TEXT,
  ts INTEGER
);
CREATE INDEX IF NOT EXISTS idx_rename_log ON rename_log(batch);
"""

# 扫描和文件监听共用同一条 upsert，避免两处字段规则漂移
UPSERT_SQL = ('INSERT INTO items(path,name,ext,media,size,mtime,loc,cat,sub,seen_run) '
              'VALUES(?,?,?,?,?,?,?,?,?,?) '
              'ON CONFLICT(path) DO UPDATE SET name=excluded.name, ext=excluded.ext, media=excluded.media, '
              'size=excluded.size, mtime=excluded.mtime, loc=excluded.loc, cat=excluded.cat, '
              'sub=excluded.sub, seen_run=excluded.seen_run, '
              'w=CASE WHEN items.mtime<>excluded.mtime OR items.size<>excluded.size THEN NULL ELSE items.w END, '
              'h=CASE WHEN items.mtime<>excluded.mtime OR items.size<>excluded.size THEN NULL ELSE items.h END, '
              'alpha=CASE WHEN items.mtime<>excluded.mtime OR items.size<>excluded.size THEN 0 ELSE items.alpha END, '
              'colors=CASE WHEN items.mtime<>excluded.mtime OR items.size<>excluded.size THEN \'\' ELSE items.colors END, '
              'dur=CASE WHEN items.mtime<>excluded.mtime OR items.size<>excluded.size THEN 0 ELSE items.dur END, '
              'meta_state=CASE WHEN items.mtime<>excluded.mtime OR items.size<>excluded.size THEN 0 ELSE items.meta_state END')


PROGRESS = {'phase': 'idle', 'scanned': 0, 'roots': 0, 'ri': 0, 'root': '',
            't0': time.time(), 'total_db': 0, 'msg': ''}
PROG_LOCK = threading.Lock()


def set_progress(**kw):
    with PROG_LOCK:
        PROGRESS.update(kw)


def get_progress():
    with PROG_LOCK:
        d = dict(PROGRESS)
    d['elapsed'] = round(time.time() - d.get('t0', time.time()), 1)
    return d


def is_cloud_placeholder(st):
    """Windows 云盘占位文件（离线/按需下载）不要 stat 后继续读，否则会触发下载。"""
    attrs = getattr(st, 'st_file_attributes', 0) or 0
    return bool(attrs & (0x1000 | 0x40000 | 0x400000))


def do_scan(full=False):
    ensure_dirs()
    roots = load_list('扫描范围.txt', default_roots())
    skip = load_list('跳过目录.txt', DEFAULT_SKIP)
    skip = [s.lower() for s in skip]
    # 程序自己所在的文件夹永远不进索引（否则会把索引库、缩略图、界面预览图收进来）
    skip.append(os.path.abspath(BASE).lower() + os.sep)

    con = connect()
    con.executescript(SCHEMA)
    cols = [r[1] for r in con.execute('PRAGMA table_info(items)')]
    if 'sub' not in cols:
        con.execute("ALTER TABLE items ADD COLUMN sub TEXT DEFAULT ''")
        con.commit()
    con.execute('CREATE INDEX IF NOT EXISTS idx_sub ON items(sub)')
    if full:
        con.execute('DELETE FROM items')
        con.commit()

    run_id = int(time.time() * 1000)
    old = {}
    for pid, path, size, mtime in con.execute('SELECT id, path, size, mtime FROM items'):
        old[path] = (pid, size, mtime)

    print('扫描范围：')
    for r in roots:
        print('  ' + r)
    print('命中文件会写入索引，跳过规则 %d 条' % len(skip))

    added = updated = scanned = 0
    seen = set()
    batch = []
    t0 = time.time()
    set_progress(phase='scan', scanned=0, roots=len(roots), ri=0, root='',
                 t0=t0, total_db=con.execute('SELECT COUNT(*) FROM items').fetchone()[0],
                 msg='正在遍历磁盘')

    def flush():
        nonlocal added, updated
        if not batch:
            return
        con.executemany(UPSERT_SQL, batch)
        con.commit()
        batch.clear()

    for ri, root in enumerate(roots, 1):
        root_low = os.path.abspath(root).lower().rstrip('\\') + '\\'
        if any(s in root_low for s in skip):
            print('  跳过（云盘/规则命中）：' + root)
            continue
        if not os.path.isdir(root):
            print('  跳过（不存在）：' + root)
            continue
        set_progress(ri=ri, root=root, msg='正在扫描 ' + root)
        for dirpath, dirnames, filenames in os.walk(root):
            low = dirpath.lower().rstrip('\\') + '\\'
            dirnames[:] = [d for d in dirnames
                           if not any(s.strip('\\') == d.lower() for s in skip)
                           and not any(s in (low + d.lower() + '\\') for s in skip)]
            for fn in filenames:
                if fn.startswith('~$') or fn.startswith('._'):
                    continue  # Office 临时锁文件 / macOS 资源叉，不是真文档
                ext = os.path.splitext(fn)[1]
                media = media_of(ext)
                if not media:
                    continue
                fpath = os.path.join(dirpath, fn)
                try:
                    st = os.stat(fpath)
                except OSError:
                    continue
                if is_cloud_placeholder(st):
                    continue
                if st.st_size <= 0:
                    continue
                # .ts 既是视频流也是 TypeScript 源码：真视频首字节是 0x47 同步字节，否则当代码跳过
                if ext.lower() == '.ts':
                    try:
                        with open(fpath, 'rb') as fh:
                            if fh.read(1) != b'\x47':
                                continue
                    except OSError:
                        continue
                scanned += 1
                if scanned % 400 == 0:
                    set_progress(scanned=scanned, msg=dirpath)
                rec = old.get(fpath)
                changed = (rec is None or rec[1] != st.st_size or rec[2] != int(st.st_mtime))
                batch.append((fpath, fn, ext.lower(), media, st.st_size, int(st.st_mtime),
                              location_of(fpath), guess_cat(fpath, media), sub_of(fpath, media), run_id))
                if changed:
                    if rec is None:
                        added += 1
                    else:
                        updated += 1
                if len(batch) >= 500:
                    flush()
            if scanned and scanned % 5000 == 0:
                print('  已处理 %d 个文件… 用时 %.0f 秒' % (scanned, time.time() - t0))

    flush()
    # 清理已不存在的条目（只清理本次覆盖范围内的）
    if not full:
        maxrun = con.execute('SELECT MAX(seen_run) FROM items').fetchone()[0] or 0
        cur = con.execute('SELECT id, path FROM items WHERE seen_run<>?', (maxrun,)).fetchall()
        gone = [(i,) for i, p in cur if any(p.lower().startswith(r.lower()) for r in roots)]
        if gone:
            con.executemany('DELETE FROM items WHERE id=?', gone)
            con.commit()
            print('清理失效记录 %d 条（已不在扫描范围或源文件已删）' % len(gone))
    con.execute('CREATE INDEX IF NOT EXISTS idx_cat2 ON items(cat, media)')
    con.commit()
    total_now = con.execute('SELECT COUNT(*) FROM items').fetchone()[0]
    con.close()
    bump_data()
    set_progress(phase='ready', scanned=scanned, total_db=total_now, msg='索引完成')
    print('扫描完成：命中 %d 个媒体文件，新增 %d，更新 %d，用时 %.0f 秒' % (scanned, added, updated, time.time() - t0))
    try:
        start_meta_index()
    except Exception:
        pass
    try:
        start_content('auto')
    except Exception:
        pass


# ---------------- 缩略图 ----------------
_thumb_lock = threading.Lock()

# 浏览器本身能显示的图片格式，直接走原文件；其余在服务端转成 PNG 再给查看器
BROWSER_IMG = {'.jpg', '.jpeg', '.png', '.gif', '.webp', '.svg', '.bmp', '.avif', '.ico'}


def preview_for(item_id, path, mtime):
    """把 tif/tiff/psd/heic/heif/jxl 这类转成 PNG 缓存，供内置查看器显示"""
    key = '%d_%d.png' % (item_id, mtime)
    out = os.path.join(PREVIEW_DIR, key[:2], key)
    if os.path.exists(out):
        return out
    try:
        if os.path.getsize(path) > 150 * 1024 * 1024:
            return None
        from PIL import Image, ImageOps
        try:
            import pillow_heif
            pillow_heif.register_heif_opener()
        except Exception:
            pass
        with _thumb_lock:
            with Image.open(path) as im:
                im = ImageOps.exif_transpose(im)
                if im.mode not in ('RGB', 'RGBA', 'L'):
                    im = im.convert('RGBA')
                im.thumbnail((4096, 4096), Image.LANCZOS)
                os.makedirs(os.path.dirname(out), exist_ok=True)
                im.save(out, 'PNG', optimize=True)
        return out
    except Exception:
        return None


def placeholder_thumb(kind, ext):
    """给视频/音频/无法解码的图片生成一张占位封面，避免界面上出现破图"""
    from PIL import Image, ImageDraw
    out = os.path.join(THUMB_DIR, '_place', '%s_%s.webp' % (kind, (ext or 'x').lstrip('.')))
    if os.path.exists(out):
        return out
    os.makedirs(os.path.dirname(out), exist_ok=True)
    im = Image.new('RGB', (360, 360), (18, 22, 30))
    d = ImageDraw.Draw(im)
    if kind == '视频':
        d.polygon([(150, 130), (150, 230), (235, 180)], fill=(120, 130, 255))
        d.text((150, 250), 'VIDEO', fill=(140, 148, 170))
    elif kind == '音频':
        for i, h in enumerate([60, 110, 150, 110, 60]):
            x = 120 + i * 26
            d.rectangle([x, 180 - h // 2, x + 14, 180 + h // 2], fill=(120, 130, 255))
        d.text((150, 250), 'AUDIO', fill=(140, 148, 170))
    else:
        label = (ext or '').lstrip('.').upper() or 'FILE'
        d.rectangle([120, 140, 240, 220], outline=(90, 100, 125), width=2)
        d.text((150, 250), label, fill=(140, 148, 170))
    im.save(out, 'WEBP', quality=80, method=2)
    return out


def _ui_font(size, bold=False):
    from PIL import ImageFont
    for p in (('C:/Windows/Fonts/msyhbd.ttc' if bold else 'C:/Windows/Fonts/msyh.ttc'),
              'C:/Windows/Fonts/msyhbd.ttc', 'C:/Windows/Fonts/arialbd.ttf'):
        try:
            return ImageFont.truetype(p, size)
        except Exception:
            pass
    return ImageFont.load_default()


def _doc_placeholder(out, ext, title):
    from PIL import Image, ImageDraw
    im = Image.new('RGB', (480, 300), (22, 26, 35))
    d = ImageDraw.Draw(im)
    d.rectangle([0, 0, 480, 7], fill=(139, 125, 255))
    label = (ext or '').lstrip('.').upper() or 'DOC'
    d.rounded_rectangle([30, 36, 116, 84], 8, fill=(44, 50, 68))
    d.text((44, 48), label, font=_ui_font(24, True), fill=(210, 216, 232))
    t = title or ('PDF 文档' if label == 'PDF' else '演示文稿')
    lines, buf = [], ''
    for ch in t:
        if d.textlength(buf + ch, font=_ui_font(26, True)) > 400:
            lines.append(buf); buf = ch
            if len(lines) >= 2: break
        else:
            buf += ch
    if buf and len(lines) < 2:
        lines.append(buf)
    y = 130
    for line in lines:
        d.text((30, y), line, font=_ui_font(26, True), fill=(232, 236, 246))
        y += 38
    d.line([30, 236, 450, 236], fill=(56, 64, 84), width=1)
    d.text((30, 252), '封面预览', font=_ui_font(15), fill=(120, 130, 152))
    os.makedirs(os.path.dirname(out), exist_ok=True)
    im.save(out, 'WEBP', quality=82, method=2)
    return out


_PDF_LOCK = threading.Lock()


def doc_cover(item_id, path, mtime, ext, out):
    """PDF / PPTX 取第一页或第一张图当封面；老 .ppt 只能出占位封面"""
    try:
        from PIL import Image
        if ext == '.pdf':
            import pypdfium2 as pdfium
            # pdfium 不是线程安全的：首页打开时几十张封面同时请求，必须串行，
            # 否则会出现 pdfium.dll 0xc0000409 整个进程闪退。
            with _PDF_LOCK:
                pdf = pdfium.PdfDocument(path)
                try:
                    page = pdf[0]
                    try:
                        w, _h = page.get_size()
                        scale = max(1.0, 480.0 / max(1, w))
                        im = page.render(scale=scale).to_pil().convert('RGB')
                    finally:
                        try:
                            page.close()
                        except Exception:
                            pass
                finally:
                    try:
                        pdf.close()
                    except Exception:
                        pass
            im.thumbnail((480, 640), Image.LANCZOS)
            os.makedirs(os.path.dirname(out), exist_ok=True)
            im.save(out, 'WEBP', quality=82, method=2)
            return out
        if ext == '.pptx':
            import io
            from pptx import Presentation
            prs = Presentation(path)
            slide = prs.slides[0]
            best = None
            for sh in slide.shapes:
                try:
                    if getattr(sh, 'shape_type', None) == 13 or hasattr(sh, 'image'):
                        blob = sh.image.blob
                        im = Image.open(io.BytesIO(blob)).convert('RGB')
                        if best is None or im.width * im.height > best.width * best.height:
                            best = im
                except Exception:
                    continue
            if best is not None:
                best.thumbnail((480, 640), Image.LANCZOS)
                os.makedirs(os.path.dirname(out), exist_ok=True)
                best.save(out, 'WEBP', quality=82, method=2)
                return out
            title = ''
            try:
                title = (slide.shapes.title.text_frame.text or '').strip()
            except Exception:
                pass
            return _doc_placeholder(out, ext, title or os.path.splitext(os.path.basename(path))[0])
    except Exception:
        pass
    return _doc_placeholder(out, ext, os.path.splitext(os.path.basename(path))[0])


# ---------------- 文档翻页预览（v2.2：PDF / PPT 在窗口里直接看） ----------------
_DOC_JOBS = {}
_DOC_JOB_LOCK = threading.Lock()
_DOC_PAGES = {}
_DOC_BAD = set()      # 转出来是空壳的缓存 PDF，别再反复重转
_DOC_EXT = ('.pdf', '.ppt', '.pptx')


class DocPending(Exception):
    """PPT 还在转 PDF，先让前端等一会儿。"""


def doc_item_row(item_id):
    con = connect()
    r = con.execute('SELECT name,ext,size,mtime,path FROM items WHERE id=?', (item_id,)).fetchone()
    con.close()
    return r


def _doc_key(path, mtime):
    return hashlib.md5((os.path.abspath(path) + '|' + str(int(mtime or 0))).encode('utf-8')).hexdigest()[:18]


def _doc_pdf_cache(path, mtime):
    return os.path.join(DOCVIEW_DIR, _doc_key(path, mtime) + '.pdf')


def _doc_convert_thread(item_id, path, out):
    try:
        _ppt_to_pdf(path, out)
        # 有的文件 WPS 会导出一个打不开的空壳 PDF，必须验一下页数再报成功
        try:
            n = _pdf_pages_cached(out)
        except Exception:
            n = 0
        if n <= 0:
            with _DOC_JOB_LOCK:
                _DOC_BAD.add(out)
            raise RuntimeError('PPT 转出来的 PDF 打不开，可能是文件本身损坏')
        state, msg = 'ready', ''
    except Exception as e:
        state, msg = 'error', str(e)[:200]
        try:
            if os.path.exists(out) and os.path.getsize(out) < 4096:
                os.remove(out)
        except Exception:
            pass
    with _DOC_JOB_LOCK:
        _DOC_JOBS[item_id] = {'state': state, 'msg': msg, 'at': time.time()}


def _doc_pdf_for(item_id, row):
    """PDF 直接用原文件；PPT/PPTX 先转一份缓存 PDF（要本机 WPS 或 PowerPoint）。"""
    path, ext, mtime = row[4], (row[1] or '').lower(), row[3]
    if ext == '.pdf':
        return path
    out = _doc_pdf_cache(path, mtime)
    if out in _DOC_BAD:
        raise RuntimeError('PPT 转出来的 PDF 打不开，可能是文件本身损坏')
    if os.path.exists(out) and os.path.getsize(out) > 0:
        try:
            if _pdf_pages_cached(out) > 0:
                return out
        except Exception:
            pass
        with _DOC_JOB_LOCK:
            _DOC_BAD.add(out)
        raise RuntimeError('PPT 转出来的 PDF 打不开，可能是文件本身损坏')
    with _DOC_JOB_LOCK:
        job = _DOC_JOBS.get(item_id)
        if job and job.get('state') == 'error' and time.time() - job.get('at', 0) < 60:
            raise RuntimeError(job.get('msg') or 'PPT 转 PDF 失败')
        if not job or job.get('state') == 'ready':
            # 还没开始，或者是缓存被清理了要重转
            _DOC_JOBS[item_id] = {'state': 'converting', 'msg': '', 'at': time.time()}
            threading.Thread(target=_doc_convert_thread, args=(item_id, path, out), daemon=True).start()
            raise DocPending()
        raise DocPending()


def _pdf_page_count(pdf_path):
    import pypdfium2 as pdfium
    with _PDF_LOCK:
        pdf = pdfium.PdfDocument(pdf_path)
        try:
            return len(pdf)
        finally:
            try:
                pdf.close()
            except Exception:
                pass


def _pdf_pages_cached(pdf_path):
    """页数按 路径+修改时间+大小 缓存，别每次点开都重新解析一遍。"""
    try:
        st = os.stat(pdf_path)
        key = (pdf_path, int(st.st_mtime), st.st_size)
    except OSError:
        key = (pdf_path, 0, 0)
    n = _DOC_PAGES.get(key)
    if n is None:
        n = _pdf_page_count(pdf_path)
        _DOC_PAGES[key] = n
    return n


def _pdf_page_image(pdf_path, page_no, width):
    """把第 page_no 页渲染成 webp 缓存；按 文件+页号+宽度 去重。"""
    import pypdfium2 as pdfium
    from PIL import Image
    width = max(360, min(2600, int(width or 1400)))
    key = hashlib.md5(('%s|%d|%d' % (os.path.abspath(pdf_path), page_no, width)).encode('utf-8')).hexdigest()
    out = os.path.join(DOCVIEW_DIR, '页', key + '.webp')
    if os.path.exists(out) and os.path.getsize(out) > 0:
        return out
    with _PDF_LOCK:
        pdf = pdfium.PdfDocument(pdf_path)
        try:
            n = len(pdf)
            if page_no < 1 or page_no > n:
                raise RuntimeError('页码超出范围（共 %d 页）' % n)
            page = pdf[page_no - 1]
            try:
                w, _h = page.get_size()
                scale = max(0.3, min(4.0, width / max(1.0, float(w))))
                im = page.render(scale=scale).to_pil()
            finally:
                try:
                    page.close()
                except Exception:
                    pass
        finally:
            try:
                pdf.close()
            except Exception:
                pass
    if im.mode not in ('RGB', 'RGBA'):
        im = im.convert('RGB')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    im.save(out, 'WEBP', quality=88, method=4)
    return out


def thumb_for(item_id, path, mtime, media='图片', ext=''):
    key = '%d_%d.webp' % (item_id, mtime)
    out = os.path.join(THUMB_DIR, key[:2], key)
    if os.path.exists(out):
        return out
    if media == '文档':
        return doc_cover(item_id, path, mtime, ext, out)
    if media == '视频':
        try:
            import imageio_ffmpeg, subprocess, tempfile
            exe = imageio_ffmpeg.get_ffmpeg_exe()
            tmp = os.path.join(tempfile.gettempdir(), 'libthumb_%d.jpg' % item_id)
            ok = False
            for ts in ('0', '0.3', '1', '2', '4', '8'):
                if os.path.exists(tmp):
                    try:
                        os.remove(tmp)
                    except OSError:
                        pass
                try:
                    # CREATE_NO_WINDOW：否则每抽一帧都会弹一个 ffmpeg 黑窗口
                    flags = subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0
                    subprocess.run([exe, '-y', '-loglevel', 'quiet', '-ss', ts, '-i', path,
                                    '-frames:v', '1', '-vf', 'scale=480:-2', '-q:v', '3', tmp],
                                   timeout=20, check=False, stdin=subprocess.DEVNULL,
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                   creationflags=flags)
                except Exception:
                    continue
                if os.path.exists(tmp) and os.path.getsize(tmp) > 1024:
                    ok = True
                    break
            if ok:
                from PIL import Image
                with Image.open(tmp) as im:
                    im = im.convert('RGB')
                    os.makedirs(os.path.dirname(out), exist_ok=True)
                    im.save(out, 'WEBP', quality=80, method=2)
                try:
                    os.remove(tmp)
                except OSError:
                    pass
                return out
        except Exception:
            pass
        return placeholder_thumb('视频', ext)
    if media != '图片':
        return placeholder_thumb(media, ext)
    os.makedirs(os.path.dirname(out), exist_ok=True)
    try:
        from PIL import Image, ImageOps
        with _thumb_lock:
            im = Image.open(path)
            im = ImageOps.exif_transpose(im)
            if im.mode in ('P', 'LA', 'CMYK'):
                im = im.convert('RGBA')
            im.thumbnail((360, 360), Image.LANCZOS)
            im.save(out, 'WEBP', quality=80, method=2)
        return out
    except Exception:
        return placeholder_thumb('文件', ext)


def image_size(path):
    try:
        from PIL import Image
        with Image.open(path) as im:
            return im.size
    except Exception:
        return (None, None)


# ---------------- 尺寸 / 透明 / 时长补建 ----------------
# 属性筛选（方图/竖图/透明底/短视频）依赖 items.w/h/alpha/dur。
# 旧索引这些字段是空的，新扫描也不会主动解码，所以放到后台低优先级补建。
META_JOB = {'running': False, 'phase': 'idle', 'done': 0, 'total': 0,
            'images': 0, 'videos': 0, 'msg': ''}
META_START_LOCK = threading.Lock()
ALPHA_EXT = {'.png', '.webp', '.gif', '.tif', '.tiff', '.psd', '.ico',
             '.avif', '.heic', '.heif', '.jxl', '.svg'}


def _alpha_of(path, ext):
    """只对可能带透明通道的格式开一次 Pillow，JPEG/BMP 直接跳过。"""
    if ext == '.svg':
        return 1
    if ext not in ALPHA_EXT:
        return 0
    try:
        from PIL import Image
        with Image.open(path) as im:
            return 1 if (im.mode in ('RGBA', 'LA', 'PA') or 'transparency' in im.info) else 0
    except Exception:
        return 0


def _colors_of(path, ext):
    """提取图片主色 Top5（十六进制），透明像素忽略。用于“找同色系素材”。"""
    if ext == '.svg':
        return ''
    try:
        from PIL import Image
        with Image.open(path) as im:
            im = im.convert('RGBA')
            im.thumbnail((72, 72))
            buckets = {}
            for r, g, b, a in im.getdata():
                if a < 32:
                    continue
                # 32 级量化，避免同一色系被拆成几十个近似色
                key = ((r // 32) * 32 + 16, (g // 32) * 32 + 16, (b // 32) * 32 + 16)
                buckets[key] = buckets.get(key, 0) + 1
        top = sorted(buckets.items(), key=lambda kv: -kv[1])[:5]
        return ','.join('#%02X%02X%02X' % k for k, _n in top)
    except Exception:
        return ''


def _image_metadata(path, ext):
    """返回 (w,h,alpha,colors)。优先 imagesize 读文件头，失败再退回 Pillow。"""
    w = h = 0
    if imagesize is not None:
        try:
            w, h = imagesize.get(path)
        except Exception:
            w = h = 0
    if (not w or not h or w < 0 or h < 0):
        try:
            from PIL import Image
            with Image.open(path) as im:
                w, h = im.size
        except Exception:
            w = h = 0
    return int(w or 0), int(h or 0), _alpha_of(path, ext), _colors_of(path, ext)


def meta_pending():
    con = connect()
    try:
        img = con.execute("SELECT COUNT(*) FROM items WHERE media='图片' AND (meta_state=0 OR colors='')").fetchone()[0]
        vid = con.execute("SELECT COUNT(*) FROM items WHERE media='视频' AND meta_state=0").fetchone()[0]
    finally:
        con.close()
    return img, vid


def start_meta_index():
    """后台补建尺寸/透明/时长；已经跑或没有待补数据就返回 False。"""
    with META_START_LOCK:
        if META_JOB.get('running'):
            return False
        img, vid = meta_pending()
        if img + vid <= 0:
            META_JOB.update(images=0, videos=0, total=0, done=0, phase='ready', msg='无需补建')
            return False
        META_JOB.update(running=True, phase='准备', done=0, total=img + vid,
                        images=img, videos=vid, msg='正在补建尺寸/透明/时长')
    threading.Thread(target=_meta_worker, daemon=True).start()
    return True


def _meta_worker():
    _low_priority()
    done = 0
    try:
        while True:
            con = connect()
            rows = con.execute(
                "SELECT id,path,ext,media FROM items WHERE (meta_state=0 OR (media='图片' AND colors='')) "
                "AND media IN ('图片','视频') ORDER BY media LIMIT 60").fetchall()
            if not rows:
                con.close()
                break
            for item_id, path, ext, media in rows:
                if media == '图片':
                    w, h, alpha, colors = _image_metadata(path, (ext or '').lower())
                    if w and h:
                        con.execute('UPDATE items SET w=?,h=?,alpha=?,colors=?,meta_state=1 WHERE id=?',
                                    (w, h, alpha, colors or '-', item_id))
                    else:
                        con.execute('UPDATE items SET meta_state=2 WHERE id=?', (item_id,))
                else:
                    dur, _vc = _probe_video(path)
                    if dur and dur > 0:
                        con.execute('UPDATE items SET dur=?,meta_state=1 WHERE id=?',
                                    (float(dur), item_id))
                    else:
                        con.execute('UPDATE items SET meta_state=2 WHERE id=?', (item_id,))
                con.commit()
            con.close()
            done += len(rows)
            META_JOB.update(done=done, total=max(META_JOB.get('total', 0), done),
                            msg='已补建 %d 项' % done)
        bump_data()
        META_JOB.update(running=False, phase='ready', done=done, total=done,
                        images=0, videos=0, msg='尺寸/透明/时长补建完成')
        print('媒体属性补建完成：%d 项' % done)
    except Exception as e:
        META_JOB.update(running=False, phase='error', msg=str(e))
        print('媒体属性补建失败：%s' % e)


_PERSON_BASE = {'人', '人物', '人像', '肖像', '有人', '人脸', 'people', 'person'}
_FEMALE_QUERY = {'女人', '女性', '女士', '美女', '女孩', 'woman', 'women', 'girl'}
_MALE_QUERY = {'男人', '男性', '男士', '男孩', 'man', 'men', 'boy'}
_PERSON_QUERY = _PERSON_BASE | _FEMALE_QUERY | _MALE_QUERY


def _match_why(q, name, path, content, tags):
    """给搜索结果标出“为什么被选中”，避免用户看不出命中来源。"""
    q = (q or '').strip()
    if not q:
        return ''
    ql = q.lower()
    tag_list = [x for x in (tags or '').split(',') if x]
    if ql in _FEMALE_QUERY:
        if '女性' in tag_list:
            return 'AI 标签「女性」（人脸检测+性别识别）'
        return 'AI 标签「人物」（性别未识别）'
    if ql in _MALE_QUERY:
        if '男性' in tag_list:
            return 'AI 标签「男性」（人脸检测+性别识别）'
        return 'AI 标签「人物」（性别未识别）'
    if ql in _PERSON_BASE:
        return 'AI 标签「人物」（人脸检测）'
    reasons = []
    if ql in (name or '').lower():
        reasons.append('文件名')
    if ql in (path or '').lower():
        reasons.append('路径')
    if ql in (content or '').lower():
        reasons.append('正文')
    for tag in (tags or '').split(','):
        if tag and ql in tag.lower():
            reasons.append('AI 标签「%s」%s' % (tag, '（人脸检测）' if tag == '人物' else ''))
            break
    if not reasons and ql in (tags or '').lower():
        reasons.append('AI 标签')
    return '、'.join(reasons)


def _filter(p):
    """把筛选参数拼成 SQL WHERE 和参数列表"""
    where, args = [], []
    if p.get('type') and p['type'] != '全部':
        where.append('media=?'); args.append(p['type'])
    if p.get('cat') and p['cat'] != '全部':
        where.append('cat=?'); args.append(p['cat'])
    if p.get('loc') and p['loc'] != '全部':
        where.append('loc=?'); args.append(p['loc'])
    if p.get('disk'):
        where.append('path LIKE ?'); args.append(p['disk'] + '%')
    if p.get('sub'):
        where.append('sub=?'); args.append(p['sub'])
    if p.get('tag'):
        where.append('EXISTS (SELECT 1 FROM item_tags it JOIN tags t ON t.id=it.tag_id '
                     'WHERE it.item_id=items.id AND t.name=?)'); args.append(p['tag'])
    if p.get('fav'):
        where.append('EXISTS (SELECT 1 FROM fav f WHERE f.item_id=items.id)')
    if p.get('q'):
        q = p['q']
        ql = q.strip().lower()
        # 人物类词按语义落到 AI 标签，避免被文件名/路径/正文里的字面命中带偏
        if ql in _FEMALE_QUERY:
            where.append("auto_tags LIKE '%女性%'")
        elif ql in _MALE_QUERY:
            where.append("auto_tags LIKE '%男性%'")
        elif ql in _PERSON_BASE:
            where.append("auto_tags LIKE '%人物%'")
        else:
            where.append('(name LIKE ? OR path LIKE ? OR content LIKE ? OR content LIKE ? OR auto_tags LIKE ?)')
            q2 = re.sub(r'\s+', '', q)
            args += ['%' + q + '%', '%' + q + '%', '%' + q + '%', '%' + q2 + '%', '%' + q + '%']
    if p.get('ext'):
        where.append('name LIKE ?'); args.append('%' + p['ext'])
    if p.get('orient'):
        if p['orient'] == 'square':
            where.append('w IS NOT NULL AND h IS NOT NULL AND ABS(w-h)<=MAX(2,MIN(w,h)*0.04)')
        elif p['orient'] == 'portrait':
            where.append('w IS NOT NULL AND h IS NOT NULL AND h>w*1.12')
        elif p['orient'] == 'landscape':
            where.append('w IS NOT NULL AND h IS NOT NULL AND w>h*1.12')
    if p.get('minw'):
        try:
            where.append('w>=?'); args.append(int(p['minw']))
        except ValueError:
            pass
    if p.get('minh'):
        try:
            where.append('h>=?'); args.append(int(p['minh']))
        except ValueError:
            pass
    if p.get('alpha'):
        where.append('alpha=1')
    if p.get('color'):
        c = (p.get('color') or '').strip().upper()
        if re.match(r'^#[0-9A-F]{6}$', c):
            where.append("colors LIKE ?"); args.append('%' + c + '%')
    if p.get('collection'):
        try:
            cid = int(p.get('collection'))
            where.append('EXISTS (SELECT 1 FROM collection_items ci '
                         'WHERE ci.item_id=items.id AND ci.collection_id=?)')
            args.append(cid)
        except (TypeError, ValueError):
            pass
    if p.get('unuseddays'):
        try:
            days = int(p.get('unuseddays'))
            where.append('(exported_at=0 OR exported_at<?)')
            args.append(int(time.time()) - 86400 * days)
        except ValueError:
            pass
    if p.get('durmin'):
        try:
            where.append('dur>=?'); args.append(float(p['durmin']))
        except ValueError:
            pass
    if p.get('durmax'):
        try:
            where.append('dur>0 AND dur<=?'); args.append(float(p['durmax']))
        except ValueError:
            pass
    if p.get('recent'):
        try:
            days = int(p['recent'])
            where.append('mtime >= ?'); args.append(int(time.time()) - 86400 * days)
        except ValueError:
            pass
    return (('WHERE ' + ' AND '.join(where)) if where else ''), args


# ---------------- 视频转码（浏览器不支持的容器） ----------------
PLAY_JOBS = {}
PLAY_LOCK = threading.Lock()
_VID_OK = ('h264', 'vp8', 'vp9', 'av1')
_MP4_CODEC_TAGS = {
    b'avc1': 'avc1', b'avc3': 'avc3', b'hvc1': 'hvc1', b'hev1': 'hev1',
    b'av01': 'av01', b'vp09': 'vp09',
}
_MP4CODEC = {'avc1': 'h264', 'avc3': 'h264', 'hvc1': 'hevc', 'hev1': 'hevc',
             'av01': 'av1', 'vp09': 'vp9'}


def _mp4_codec_hint(path):
    """不启动 ffmpeg，直接扫 MP4 头/尾的 sample entry，快速判断编码。
    这样普通 H.264 MP4 打开时不必再等一次 ffmpeg -i。"""
    try:
        size = os.path.getsize(path)
        data = b''
        with open(path, 'rb') as f:
            data = f.read(min(size, 2 * 1024 * 1024))
            if size > 4 * 1024 * 1024:
                f.seek(max(0, size - 2 * 1024 * 1024))
                data += f.read(2 * 1024 * 1024)
        for tag, name in _MP4_CODEC_TAGS.items():
            if tag in data:
                return name
    except Exception:
        pass
    return ''


def _ffmpeg_exe():
    import imageio_ffmpeg
    return imageio_ffmpeg.get_ffmpeg_exe()


def _probe_video(path):
    """用 ffmpeg -i 读时长和视频编码；失败返回 (0, '')"""
    try:
        flags = subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0
        p = subprocess.run([_ffmpeg_exe(), '-hide_banner', '-i', path],
                           capture_output=True, timeout=20, creationflags=flags,
                           stdin=subprocess.DEVNULL)
        txt = (p.stderr or b'').decode('utf-8', 'replace')
        dur = 0.0
        m = re.search(r'Duration: (\d+):(\d+):(\d+(?:\.\d+)?)', txt)
        if m:
            dur = int(m.group(1)) * 3600 + int(m.group(2)) * 60 + float(m.group(3))
        vc = ''
        m = re.search(r'Stream #.*?Video: ([A-Za-z0-9_]+)', txt)
        if m:
            vc = m.group(1).lower()
        return dur, vc
    except Exception:
        return 0.0, ''


def play_cache_path(item_id, mtime):
    return os.path.join(PLAY_DIR, '%d_%d.mp4' % (item_id, mtime))


def _clean_play_cache():
    """播放缓存超过 30 天就删（只删缓存，不动原文件）"""
    try:
        now = time.time()
        for f in os.listdir(PLAY_DIR):
            p = os.path.join(PLAY_DIR, f)
            if os.path.isfile(p) and now - os.path.getmtime(p) > 86400 * 30:
                try:
                    os.remove(p)
                except OSError:
                    pass
    except OSError:
        pass


def _run_transcode(item_id, src, out, dur):
    job = PLAY_JOBS.get(item_id)
    tmp = out + '.part.mp4'
    try:
        os.makedirs(PLAY_DIR, exist_ok=True)
        flags = subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0
        cmd = [_ffmpeg_exe(), '-y', '-hide_banner', '-loglevel', 'error',
               '-i', src, '-map', '0:v:0', '-map', '0:a:0?',
               '-c:v', 'libx264', '-preset', 'ultrafast', '-crf', '26',
               '-vf', 'scale=min(960\\,iw):min(960\\,ih):force_original_aspect_ratio=decrease:force_divisible_by=2',
               '-pix_fmt', 'yuv420p', '-threads', '4',
               '-c:a', 'aac', '-b:a', '96k', '-ac', '2',
               '-movflags', '+faststart', '-progress', 'pipe:1', '-nostats', tmp]
        proc = subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                stdin=subprocess.DEVNULL, text=True, bufsize=1,
                                encoding='utf-8', errors='replace', creationflags=flags)
        tail = []
        for line in proc.stdout:
            line = line.strip()
            if line.startswith('out_time_ms='):
                try:
                    sec = int(line.split('=', 1)[1]) / 1e6
                    if dur > 0 and job is not None:
                        job['pct'] = max(job.get('pct', 0), max(0, min(99, int(sec / dur * 100))))
                except ValueError:
                    pass
            elif line:
                tail.append(line)
                tail = tail[-5:]
        code = proc.wait()
        if code == 0 and os.path.exists(tmp) and os.path.getsize(tmp) > 1024:
            os.replace(tmp, out)
            if job is not None:
                job['pct'] = 100
                job['state'] = 'ready'
                job['msg'] = '已转好'
        else:
            try:
                os.remove(tmp)
            except OSError:
                pass
            if job is not None:
                job['state'] = 'error'
                job['msg'] = '转码失败：' + (' / '.join(tail)[-160:] or '视频可能损坏')
    except Exception as e:
        try:
            if os.path.exists(tmp):
                os.remove(tmp)
        except OSError:
            pass
        if job is not None:
            job['state'] = 'error'
            job['msg'] = '转码失败：' + str(e)[:160]


_MPV_PROC = {'proc': None, 'id': None}


def mpv_exe():
    """内置 mpv：打包版在 _MEIPASS/mpv，源码运行在 _工具/mpv"""
    cands = []
    mei = getattr(sys, '_MEIPASS', '')
    if mei:
        cands.append(os.path.join(mei, 'mpv', 'mpv.exe'))
    cands.append(os.path.join(TOOLS, 'mpv', 'mpv.exe'))
    cands.append(os.path.join(BASE, 'mpv', 'mpv.exe'))
    for p in cands:
        if os.path.exists(p):
            return p
    return ''


def launch_mpv(path, title):
    exe = mpv_exe()
    if not exe:
        return False, '没有找到内置播放器 mpv.exe'
    try:
        old = _MPV_PROC.get('proc')
        if old is not None and old.poll() is None:
            try:
                old.terminate()
                old.wait(timeout=1.0)
            except Exception:
                try:
                    old.kill()
                except Exception:
                    pass
        flags = subprocess.CREATE_NO_WINDOW if os.name == 'nt' else 0
        proc = subprocess.Popen(
            [exe, '--no-terminal', '--force-window=yes', '--keep-open=no', '--osc=yes',
             '--geometry=80%', '--hwdec=auto-safe', '--title=素材坞 · ' + (title or ''), '--', path],
            stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
            creationflags=flags)
        _MPV_PROC.update(proc=proc, id=title)
        return True, ''
    except Exception as e:
        return False, str(e)[:160]


def play_state(item_id, path, mtime, ext, allow_transcode=True):
    """返回 {'mode': direct/ready/mpv/transcoding/unsupported/error, 'url','pct','msg','reason'}"""
    codec, reason = '', (ext or '').lstrip('.').upper() + ' 格式'
    if ext in DIRECT_VIDEO:
        if ext in ('.mp4', '.m4v'):
            tag = _mp4_codec_hint(path)
            codec = _MP4CODEC.get(tag, '')
            if not codec or codec in _VID_OK:
                return {'mode': 'direct', 'url': '/file/%d' % item_id, 'codec': codec}
            reason = 'MP4 的 %s 编码' % ('HEVC/H.265' if codec == 'hevc' else codec.upper())
        else:
            return {'mode': 'direct', 'url': '/file/%d' % item_id}
    # 浏览器内核播不了的（MOV/MKV/AVI、HEVC MP4…）优先交给内置 mpv 直接播；
    # 只有显式请求 transcode=1 时才走 540p 预览转码。
    if not allow_transcode and mpv_exe():
        return {'mode': 'mpv', 'reason': reason, 'codec': codec}
    out = play_cache_path(item_id, mtime)
    if os.path.exists(out) and os.path.getsize(out) > 1024:
        return {'mode': 'ready', 'url': '/play/%d' % item_id}
    job = PLAY_JOBS.get(item_id)
    if job is None:
        if not allow_transcode:
            return {'mode': 'unsupported', 'reason': reason, 'codec': codec, 'can_transcode': True}
        dur, _vc = _probe_video(path)
        _clean_play_cache()
        job = {'state': 'running', 'pct': 0, 'msg': '正在生成预览', 't0': time.time()}
        PLAY_JOBS[item_id] = job
        threading.Thread(target=_run_transcode, args=(item_id, path, out, dur),
                         daemon=True).start()
    if job.get('state') == 'error':
        return {'mode': 'error', 'msg': job.get('msg') or '转码失败', 'reason': reason}
    if job.get('state') == 'ready':
        return {'mode': 'ready', 'url': '/play/%d' % item_id}
    return {'mode': 'transcoding', 'pct': job.get('pct', 0), 'msg': job.get('msg', '正在生成预览'),
            'reason': reason}


# ---------------- HTTP ----------------
# ---------------- 待删除箱 ----------------
def parse_ids(ids_s, limit=500):
    ids = []
    for s in (ids_s or '').split(','):
        s = s.strip()
        if s.isdigit() and int(s) > 0 and int(s) not in ids:
            ids.append(int(s))
    return ids[:limit]


def _unique_target(folder, name):
    target = os.path.join(folder, name)
    if not os.path.exists(target):
        return target
    stem, ext = os.path.splitext(name)
    for i in range(2, 200):
        t = os.path.join(folder, '%s (%d)%s' % (stem, i, ext))
        if not os.path.exists(t):
            return t
    return os.path.join(folder, '%s (%s)%s' % (stem, uuid.uuid4().hex[:6], ext))


def _snapshot_links(con, item_id):
    tags = [r[0] for r in con.execute(
        'SELECT t.name FROM item_tags it JOIN tags t ON t.id=it.tag_id WHERE it.item_id=?', (item_id,)).fetchall()]
    fav = 1 if con.execute('SELECT 1 FROM fav WHERE item_id=?', (item_id,)).fetchone() else 0
    return tags, fav


def trash_one(con, item_id, batch, now):
    row = con.execute('SELECT path,name,ext,media,size,mtime FROM items WHERE id=?', (item_id,)).fetchone()
    if not row:
        return {'id': item_id, 'ok': False, 'msg': '没有这条记录'}
    path, name, ext, media, size, mtime = row
    if not os.path.exists(path):
        con.execute('DELETE FROM items WHERE id=?', (item_id,))
        con.execute('DELETE FROM item_tags WHERE item_id=?', (item_id,))
        con.execute('DELETE FROM fav WHERE item_id=?', (item_id,))
        return {'id': item_id, 'ok': False, 'cleaned': True, 'name': name,
                'msg': '文件已不在原位，已清掉索引'}
    tags, fav = _snapshot_links(con, item_id)
    day = time.strftime('%Y%m%d', time.localtime(now))
    destdir = os.path.join(TRASH_DIR, day, batch)
    os.makedirs(destdir, exist_ok=True)
    dest = _unique_target(destdir, '%d_%s' % (item_id, name))
    try:
        shutil.move(path, dest)
    except Exception as e:
        return {'id': item_id, 'ok': False, 'name': name, 'msg': '移到待删除失败：' + str(e)}
    con.execute('INSERT INTO trash(item_id,orig_path,trash_path,name,ext,media,size,mtime,deleted_at,expire_at,batch,tags,fav)'
                ' VALUES(?,?,?,?,?,?,?,?,?,?,?,?,?)',
                (item_id, path, dest, name, ext or '', media or '', size or 0, mtime or 0,
                 int(now), int(now + TRASH_DAYS * 86400), batch,
                 json.dumps(tags, ensure_ascii=False), fav))
    con.execute('DELETE FROM item_tags WHERE item_id=?', (item_id,))
    con.execute('DELETE FROM fav WHERE item_id=?', (item_id,))
    con.execute('DELETE FROM items WHERE id=?', (item_id,))
    return {'id': item_id, 'ok': True, 'name': name, 'size': size or 0}


def api_trash_add(self, ids_s):
    ids = parse_ids(ids_s, 5000)
    if not ids:
        self._json({'ok': False, 'msg': '没有选中任何文件'}, 400)
        return
    batch = time.strftime('%Y%m%d_%H%M%S_', time.localtime()) + uuid.uuid4().hex[:6]
    con = connect()
    moved, failed = [], []
    now = time.time()
    for item_id in ids:
        r = trash_one(con, item_id, batch, now)
        (moved if r.get('ok') else failed).append(r)
    con.commit()
    con.close()
    cleaned = sum(1 for r in failed if r.get('cleaned'))
    if moved or cleaned:
        bump_data()
    self._json({'ok': bool(moved or cleaned), 'moved': len(moved), 'cleaned': cleaned,
                'failed': failed, 'batch': batch,
                'names': [m.get('name') for m in moved],
                'bytes': sum((m.get('size') or 0) for m in moved)})


def _clean_expired_trash(con):
    now = time.time()
    rows = con.execute('SELECT id,trash_path FROM trash WHERE expire_at>0 AND expire_at<?', (now,)).fetchall()
    for tid, p in rows:
        try:
            if p and os.path.exists(p):
                os.remove(p)
        except OSError:
            continue
        con.execute('DELETE FROM trash WHERE id=?', (tid,))
    if rows:
        con.commit()


def _trash_count():
    try:
        con = connect()
        n = con.execute('SELECT COUNT(*) FROM trash').fetchone()[0]
        con.close()
        return n
    except Exception:
        return 0


def api_trash_list(self):
    con = connect()
    _clean_expired_trash(con)
    rows = con.execute('SELECT id,item_id,orig_path,name,ext,media,size,deleted_at,expire_at,batch,tags,fav'
                       ' FROM trash ORDER BY deleted_at DESC,id DESC').fetchall()
    con.close()
    items = [{'id': r[0], 'item_id': r[1], 'path': r[2], 'name': r[3], 'ext': r[4], 'media': r[5],
              'size': r[6], 'deleted_at': r[7], 'expire_at': r[8], 'batch': r[9],
              'tags': json.loads(r[10] or '[]'), 'fav': bool(r[11])} for r in rows]
    self._json({'items': items, 'count': len(items), 'bytes': sum(x['size'] or 0 for x in items),
                'days': TRASH_DAYS})


def trash_restore(con, tid):
    row = con.execute('SELECT orig_path,trash_path,name,ext,size,mtime,tags,fav FROM trash WHERE id=?', (tid,)).fetchone()
    if not row:
        return {'id': tid, 'ok': False, 'msg': '记录不存在'}
    orig, src, name, ext, size, mtime, tags_s, fav = row
    if not src or not os.path.exists(src):
        con.execute('DELETE FROM trash WHERE id=?', (tid,))
        return {'id': tid, 'ok': False, 'name': name, 'msg': '待删除箱里的文件已丢失'}
    folder = os.path.dirname(orig)
    try:
        os.makedirs(folder, exist_ok=True)
    except OSError as e:
        return {'id': tid, 'ok': False, 'name': name, 'msg': '原目录不可写：' + str(e)}
    target = orig if not os.path.exists(orig) else _unique_target(folder, os.path.splitext(name)[0] + ' (还原)' + (ext or ''))
    try:
        shutil.move(src, target)
    except Exception as e:
        return {'id': tid, 'ok': False, 'name': name, 'msg': '还原失败：' + str(e)}
    st = os.stat(target)
    media = media_of(os.path.splitext(target)[1])
    con.execute('INSERT INTO items(path,name,ext,media,size,mtime,loc,cat,sub,seen_run)'
                ' VALUES(?,?,?,?,?,?,?,?,?,?) ON CONFLICT(path) DO UPDATE SET name=excluded.name,'
                ' ext=excluded.ext,media=excluded.media,size=excluded.size,mtime=excluded.mtime,'
                ' loc=excluded.loc,cat=excluded.cat,sub=excluded.sub,seen_run=excluded.seen_run',
                (target, os.path.basename(target), os.path.splitext(target)[1].lower(), media or '',
                 st.st_size, int(st.st_mtime), location_of(target), guess_cat(target, media or ''),
                 sub_of(target, media or ''), int(time.time() * 1000)))
    item_id = con.execute('SELECT id FROM items WHERE path=?', (target,)).fetchone()[0]
    for name in json.loads(tags_s or '[]'):
        con.execute('INSERT OR IGNORE INTO tags(name) VALUES(?)', (name,))
        tag_id = con.execute('SELECT id FROM tags WHERE name=?', (name,)).fetchone()[0]
        con.execute('INSERT OR IGNORE INTO item_tags(item_id,tag_id) VALUES(?,?)', (item_id, tag_id))
    if fav:
        con.execute('INSERT OR IGNORE INTO fav(item_id,created_at) VALUES(?,?)', (item_id, int(time.time())))
    con.execute('DELETE FROM trash WHERE id=?', (tid,))
    return {'id': tid, 'ok': True, 'name': os.path.basename(target), 'path': target}


def api_trash_restore(self, ids_s):
    ids = parse_ids(ids_s, 500)
    if not ids:
        self._json({'ok': False, 'msg': '没有指定要还原的记录'}, 400)
        return
    con = connect()
    ok, failed = [], []
    for tid in ids:
        r = trash_restore(con, tid)
        (ok if r.get('ok') else failed).append(r)
    con.commit(); con.close()
    if ok:
        bump_data()
    self._json({'ok': True, 'restored': len(ok), 'failed': failed})


def api_trash_undo(self):
    con = connect()
    batch = con.execute('SELECT batch FROM trash ORDER BY deleted_at DESC,id DESC LIMIT 1').fetchone()
    if not batch or not batch[0]:
        con.close()
        self._json({'ok': False, 'msg': '没有可撤销的删除'}, 404)
        return
    ids = [r[0] for r in con.execute('SELECT id FROM trash WHERE batch=?', (batch[0],)).fetchall()]
    con.close()
    api_trash_restore(self, ','.join(str(i) for i in ids))


def api_trash_clear(self):
    con = connect()
    rows = con.execute('SELECT trash_path FROM trash').fetchall()
    removed = 0
    for (p,) in rows:
        try:
            if p and os.path.exists(p):
                os.remove(p)
                removed += 1
        except OSError:
            pass
    con.execute('DELETE FROM trash')
    con.commit(); con.close()
    bump_data()
    self._json({'ok': True, 'removed': removed})


# ---------------- 标签、收藏 ----------------
def _tag_list(con, item_id):
    return [r[0] for r in con.execute(
        'SELECT t.name FROM item_tags it JOIN tags t ON t.id=it.tag_id WHERE it.item_id=? ORDER BY t.name',
        (item_id,)).fetchall()]


def api_tag_add(self, ids_s, name):
    ids = parse_ids(ids_s, 500)
    name = (name or '').strip()
    if not name or len(name) > 24:
        self._json({'ok': False, 'msg': '标签需为 1–24 个字'}, 400)
        return
    con = connect()
    con.execute('INSERT OR IGNORE INTO tags(name) VALUES(?)', (name,))
    tag_id = con.execute('SELECT id FROM tags WHERE name=?', (name,)).fetchone()[0]
    n = 0
    for item_id in ids:
        if con.execute('SELECT 1 FROM items WHERE id=?', (item_id,)).fetchone():
            con.execute('INSERT OR IGNORE INTO item_tags(item_id,tag_id) VALUES(?,?)', (item_id, tag_id))
            n += 1
    con.commit(); con.close()
    if n:
        bump_data()
    self._json({'ok': True, 'tag': name, 'count': n})


def api_tag_remove(self, ids_s, name):
    ids = parse_ids(ids_s, 500)
    con = connect()
    tag_id = con.execute('SELECT id FROM tags WHERE name=?', ((name or '').strip(),)).fetchone()
    if not tag_id:
        con.close()
        self._json({'ok': False, 'msg': '没有这个标签'}, 404)
        return
    n = 0
    for item_id in ids:
        cur = con.execute('DELETE FROM item_tags WHERE item_id=? AND tag_id=?', (item_id, tag_id[0]))
        n += cur.rowcount
    con.commit(); con.close()
    bump_data()
    self._json({'ok': True, 'tag': name, 'removed': n})


def api_tag_delete(self, name):
    name = (name or '').strip()
    con = connect()
    row = con.execute('SELECT id FROM tags WHERE name=?', (name,)).fetchone()
    if row:
        con.execute('DELETE FROM item_tags WHERE tag_id=?', (row[0],))
        con.execute('DELETE FROM tags WHERE id=?', (row[0],))
        con.commit()
        bump_data()
    con.close()
    self._json({'ok': True})


def api_tags(self):
    con = connect()
    rows = con.execute('SELECT t.name,COUNT(it.item_id) FROM tags t LEFT JOIN item_tags it ON it.tag_id=t.id'
                       ' GROUP BY t.id ORDER BY COUNT(it.item_id) DESC,t.name').fetchall()
    con.close()
    self._json({'tags': [{'name': r[0], 'n': r[1]} for r in rows]})


def api_item_tags(self, item_id):
    con = connect()
    row = con.execute('SELECT id,name,path FROM items WHERE id=?', (item_id,)).fetchone()
    if not row:
        con.close()
        self._json({'error': 'not found'}, 404)
        return
    con.close()
    con = connect()
    tags = _tag_list(con, item_id)
    fav = bool(con.execute('SELECT 1 FROM fav WHERE item_id=?', (item_id,)).fetchone())
    con.close()
    self._json({'id': item_id, 'tags': tags, 'fav': fav})


def api_fav(self, ids_s, on):
    ids = parse_ids(ids_s, 500)
    con = connect()
    n = 0
    for item_id in ids:
        if not con.execute('SELECT 1 FROM items WHERE id=?', (item_id,)).fetchone():
            continue
        if on:
            con.execute('INSERT OR IGNORE INTO fav(item_id,created_at) VALUES(?,?)', (item_id, int(time.time())))
        else:
            con.execute('DELETE FROM fav WHERE item_id=?', (item_id,))
        n += 1
    con.commit(); con.close()
    if n:
        bump_data()
    self._json({'ok': True, 'count': n, 'on': bool(on)})


# ---------------- 哈希、重复清理 ----------------
DEDUPE_JOB = {'running': False, 'phase': 'idle', 'done': 0, 'total': 0, 'msg': '', 't0': 0, 'found': 0}


def _dedupe_set(**kw):
    DEDUPE_JOB.update(kw)


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, 'rb') as f:
        while True:
            b = f.read(1024 * 1024)
            if not b:
                break
            h.update(b)
    return h.hexdigest()


def file_fingerprint(path):
    """小文件算完整 SHA-256；大文件用 大小+首/中/尾各 1MB 的 BLAKE2b，
    避免为了查重把几百 MB 的视频/画册从头读到尾，实际重复判定足够可靠。"""
    size = os.path.getsize(path)
    if size <= 8 * 1024 * 1024:
        return sha256_file(path)
    h = hashlib.blake2b(digest_size=16)
    h.update(str(size).encode('ascii'))
    chunk = 1024 * 1024
    with open(path, 'rb') as f:
        for pos in (0, max(0, size // 2 - chunk // 2), max(0, size - chunk)):
            f.seek(pos)
            h.update(f.read(chunk))
    return 'q:' + h.hexdigest()


def _image_for_hash(path, item_id=None, mtime=None):
    # 优先用已经生成过的缩略图，比每次重开 4K 原图快很多
    if item_id and mtime:
        key = '%d_%d.webp' % (int(item_id), int(mtime))
        t = os.path.join(THUMB_DIR, key[:2], key)
        try:
            if os.path.exists(t):
                from PIL import Image
                return Image.open(t), True
        except Exception:
            pass
    key = None
    try:
        st = os.stat(path)
        key = os.path.join(THUMB_DIR, '_hash', '%s_%d.webp' % (hashlib.md5(path.encode('utf-8')).hexdigest(), int(st.st_mtime)))
        if os.path.exists(key):
            from PIL import Image
            return Image.open(key), True
    except Exception:
        pass
    from PIL import Image, ImageOps
    im = Image.open(path)
    # 先看文件头尺寸，再 EXIF 旋转；否则 exif_transpose 会直接解码上亿像素大图
    if im.width * im.height > 16_000_000:
        im.close()
        raise ValueError('image too large')
    im = ImageOps.exif_transpose(im)
    if im.mode in ('P', 'LA', 'CMYK'):
        im = im.convert('RGBA')
    return im, False


def dhash_file(path, item_id=None, mtime=None):
    """64 位差值哈希，返回 (哈希, 是否透明, 宽, 高)"""
    im, cached = _image_for_hash(path, item_id, mtime)
    try:
        w, h = im.size
        if not cached and w * h > 16_000_000:
            # 上亿像素的超大图解码会占满几分钟 CPU，查相似直接跳过
            raise ValueError('image too large')
        if cached:
            # 缩略图尺寸不是原图尺寸，只读原图文件头补回宽高
            try:
                from PIL import Image
                ow, oh = Image.open(path).size
                if ow and oh:
                    w, h = ow, oh
            except Exception:
                pass
        alpha = 0
        if im.mode in ('RGBA', 'LA') or 'transparency' in getattr(im, 'info', {}):
            a = im.convert('RGBA').getchannel('A')
            if a.getextrema()[0] < 250:
                alpha = 1
        g = im.convert('L').resize((9, 8), 1)
        px = list(g.getdata())
        bits = 0
        for y in range(8):
            for x in range(8):
                bits = (bits << 1) | (1 if px[y * 9 + x] > px[y * 9 + x + 1] else 0)
        return '%016x' % bits, alpha, w, h
    finally:
        if not cached:
            try:
                im.close()
            except Exception:
                pass


def _hamming(a, b):
    return (int(a, 16) ^ int(b, 16)).bit_count()


def _sim_item(r, dist=None):
    it = {'id': r[0], 'name': r[1], 'ext': r[2], 'media': r[3], 'size': r[4],
          'mtime': r[5], 'loc': r[6], 'cat': r[7], 'w': r[8], 'h': r[9], 'path': r[10],
          'sub': r[11] or '', 'auto_tags': (r[13] or '').split(',') if r[13] else [],
          'snip': r[14] or '', 'fav': bool(r[15]),
          'tags': (r[16] or '').split('|') if r[16] else []}
    if dist is not None:
        it['dist'] = dist
    return it


def api_similar_image(handler):
    """以图搜图：本地 dHash 比对，不联网、不上传。请求体 {image: dataURL/纯 base64}。
    传 ocr=1 时顺带对这张图（通常是查看器里框出来的区域）做本地 OCR，再按识别出的文字搜库里正文。"""
    d = getattr(handler, '_json_body', {}) or {}
    raw = (d.get('image') or '').strip()
    if ',' in raw and raw.lower().startswith('data:'):
        raw = raw.split(',', 1)[1]
    if not raw:
        handler._json({'ok': False, 'msg': '没有收到图片'}, 400)
        return
    tmp = ''
    ocr_text = ''
    try:
        data = base64.b64decode(raw, validate=False)
        if len(data) > 24 * 1024 * 1024:
            handler._json({'ok': False, 'msg': '图片太大，换一张 24MB 以内的'}, 400)
            return
        fd, tmp = tempfile.mkstemp(suffix='.jpg')
        with os.fdopen(fd, 'wb') as f:
            f.write(data)
        ph, _alpha, _w, _h = dhash_file(tmp)
        if d.get('ocr'):
            try:
                ocr_text = re.sub(r'\s+', '', ocr_file(tmp) or '')
            except Exception:
                ocr_text = ''
    except Exception as e:
        handler._json({'ok': False, 'msg': '这张图读不出来：' + str(e)[:80]}, 400)
        return
    finally:
        if tmp:
            try:
                os.unlink(tmp)
            except Exception:
                pass
    con = connect()
    SEL = ('SELECT id,name,ext,media,size,mtime,loc,cat,w,h,path,sub,phash,auto_tags,'
           'substr(content,1,120),'
           '(SELECT 1 FROM fav f WHERE f.item_id=items.id),'
           '(SELECT group_concat(t.name,\'|\') FROM item_tags it JOIN tags t ON t.id=it.tag_id WHERE it.item_id=items.id)'
           ' FROM items ')
    rows = con.execute(SEL + 'WHERE phash<>"" AND media="图片"').fetchall()
    scored = []
    for r in rows:
        try:
            dist = _hamming(ph, r[12])
        except Exception:
            continue
        if dist <= 8:
            scored.append((dist, r))
    scored.sort(key=lambda x: x[0])
    items = [_sim_item(r, dist) for dist, r in scored[:60]]
    seen = {x['id'] for x in items}
    ocr_items = []
    if ocr_text and len(ocr_text) >= 2:
        keys = [ocr_text[:24]]
        if len(ocr_text) > 4:
            for i in range(0, min(len(ocr_text), 16), 4):
                seg = ocr_text[i:i + 4]
                if len(seg) >= 2 and seg not in keys:
                    keys.append(seg)
        for kw in keys[:6]:
            like = '%' + kw + '%'
            try:
                rs = con.execute(SEL + 'WHERE media="图片" AND (content LIKE ? OR name LIKE ? OR auto_tags LIKE ?) LIMIT 24',
                                 (like, like, like)).fetchall()
            except Exception:
                rs = []
            for r in rs:
                if r[0] in seen:
                    continue
                seen.add(r[0])
                ocr_items.append(_sim_item(r))
            if len(ocr_items) >= 40:
                break
    con.close()
    handler._json({'ok': True, 'total': len(items), 'items': items, 'hash': ph,
                   'ocr_text': ocr_text[:40], 'ocr_items': ocr_items[:40]})


def api_feedback(handler):
    """搜索反馈闭环：点“有用”就把这次搜索词记成这个素材的标签，下次更容易命中。"""
    d = getattr(handler, '_json_body', {}) or {}
    try:
        item_id = int(d.get('id') or 0)
    except Exception:
        item_id = 0
    q = (d.get('q') or '').strip()[:24]
    verdict = (d.get('verdict') or '').strip()
    if not item_id or verdict not in ('up', 'down'):
        handler._json({'ok': False, 'msg': '参数不完整'}, 400)
        return
    con = connect()
    if not con.execute('SELECT 1 FROM items WHERE id=?', (item_id,)).fetchone():
        con.close()
        handler._json({'ok': False, 'msg': '素材不存在'}, 404)
        return
    con.execute('INSERT INTO feedback(item_id,q,verdict,ts) VALUES(?,?,?,?)',
                (item_id, q, verdict, int(time.time())))
    if verdict == 'up' and q and len(q) <= 24:
        con.execute('INSERT OR IGNORE INTO tags(name) VALUES(?)', (q,))
        tag_id = con.execute('SELECT id FROM tags WHERE name=?', (q,)).fetchone()[0]
        con.execute('INSERT OR IGNORE INTO item_tags(item_id,tag_id) VALUES(?,?)', (item_id, tag_id))
    con.commit()
    con.close()
    bump_data()
    handler._json({'ok': True, 'learned': bool(verdict == 'up' and q)})



def start_dedupe():
    if DEDUPE_JOB.get('running'):
        return False
    DEDUPE_JOB.update({'running': True, 'phase': '准备', 'done': 0, 'total': 0, 'msg': '正在找候选…',
                       't0': time.time(), 'found': 0})
    threading.Thread(target=_dedupe_worker, daemon=True).start()
    return True


def _cloud_path(path):
    p = (path or '').lower().replace('/', '\\')
    return any(k in p for k in ('\\wps cloud', '\\onedrive', '\\dropbox', '\\google drive',
                                '\\iclouddrive', '\\cachedata\\'))


def _sha_row(row):
    item_id, path, mtime, size = row
    try:
        if _cloud_path(path):
            return item_id, '!cloud', mtime
        # 先用索引里的大小判断，避免为几百 MB 的老文件去碰可能休眠的外接盘
        if (size or 0) > 64 * 1024 * 1024:
            return item_id, '!big', mtime
        if not os.path.exists(path):
            return item_id, '', mtime
        st = os.stat(path)
        # 云盘占位文件读取会触发下载/长时间等待，直接跳过
        if getattr(st, 'st_file_attributes', 0) & 0x400000:
            return item_id, '!cloud', mtime
        return item_id, file_fingerprint(path), mtime
    except Exception:
        return item_id, '', mtime


def _hash_row(row):
    item_id, path, mtime, size = row
    try:
        if _cloud_path(path):
            return item_id, '!cloud', 0, 0, 0, mtime
        if not os.path.exists(path):
            return item_id, None, 0, 0, 0, mtime
        return (item_id,) + dhash_file(path, item_id, mtime) + (mtime,)
    except Exception:
        return item_id, None, 0, 0, 0, mtime


def _dedupe_worker():
    _low_priority()
    con = None
    try:
        from concurrent.futures import ThreadPoolExecutor, as_completed
        con = connect()
        size_rows = con.execute(
            'SELECT id,path,mtime,size FROM items WHERE size>0 AND size IN (SELECT size FROM items GROUP BY size HAVING COUNT(*)>1)'
            ' AND (sha="" OR hash_mtime<mtime)').fetchall()
        img_rows = con.execute(
            'SELECT id,path,mtime,size FROM items WHERE media="图片"'
            ' AND ext IN (".jpg",".jpeg",".png",".webp",".gif",".bmp",".tif",".tiff",".avif")'
            ' AND (phash="" OR hash_mtime<mtime OR w IS NULL)').fetchall()
        img_rows = [r for r in img_rows if (r[3] or 0) <= 50 * 1024 * 1024 and not _cloud_path(r[1])]
        def _has_thumb(r):
            try:
                k = '%d_%d.webp' % (int(r[0]), int(r[2]))
                return os.path.exists(os.path.join(THUMB_DIR, k[:2], k))
            except Exception:
                return False
        # 大图没有缩略图时解码很慢，先跳过；浏览过一次生成缩略图后再分析会快很多
        img_rows = [r for r in img_rows if (r[3] or 0) <= 1.5 * 1024 * 1024 or _has_thumb(r)]
        vid_ids = [r[0] for r in con.execute('SELECT id FROM items WHERE media="视频" AND dur<=0').fetchall()]
        total = len(size_rows) + len(img_rows) + len(vid_ids)
        _dedupe_set(total=total, msg='共 %d 个文件需要分析' % total)
        done = 0
        # 并行读盘 / 解码；SQLite 写入仍只在主线程，避免锁竞争
        # PIL 的 resize/convert 会较长时间持有 GIL，线程太多反而饿死主线程的进度/写库
        workers = min(2, os.cpu_count() or 2)
        with ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_sha_row, r) for r in size_rows]
            for fut in as_completed(futs):
                item_id, sha, mt = fut.result()
                con.execute('UPDATE items SET sha=?,hash_mtime=? WHERE id=?', (sha, mt, item_id))
                done += 1
                if done % 30 == 0:
                    con.commit()
                    _dedupe_set(done=done, phase='查重', msg='正在计算文件指纹 %d/%d' % (done, total))
        con.commit()
        with ThreadPoolExecutor(max_workers=workers) as ex:
            futs = [ex.submit(_hash_row, r) for r in img_rows]
            for fut in as_completed(futs):
                item_id, ph, alpha, w, h, mt = fut.result()
                if ph is None or ph == '!cloud':
                    con.execute('UPDATE items SET hash_mtime=? WHERE id=?', (mt, item_id))
                else:
                    con.execute('UPDATE items SET phash=?,alpha=?,w=COALESCE(w,?),h=COALESCE(h,?),hash_mtime=? WHERE id=?',
                                (ph, alpha, w, h, mt, item_id))
                done += 1
                if done % 25 == 0:
                    con.commit()
                    _dedupe_set(done=done, phase='查相似', msg='正在看图片 %d/%d' % (done, total))
        con.commit()
        for item_id in vid_ids:
            row = con.execute('SELECT path FROM items WHERE id=?', (item_id,)).fetchone()
            if row:
                try:
                    dur, _ = _probe_video(row[0])
                    con.execute('UPDATE items SET dur=? WHERE id=?', (dur or 0, item_id))
                except Exception:
                    pass
            done += 1
            if done % 50 == 0:
                con.commit()
                _dedupe_set(done=done, phase='视频时长', msg='正在读视频信息 %d/%d' % (done, total))
        con.commit()
        bump_data()
        _dedupe_set(running=False, phase='ready', done=total, msg='分析完成')
    except Exception as e:
        _dedupe_set(running=False, phase='error', msg=str(e))
    finally:
        if con:
            try:
                con.close()
            except Exception:
                pass


def dup_exact_plan():
    """返回所有完全重复组里的非保留项，用于“一键清理完全重复”"""
    con = connect()
    rows = con.execute('SELECT id,size,mtime,w,h,sha FROM items WHERE sha<>"" AND sha NOT LIKE "!%"').fetchall()
    con.close()
    groups = {}
    for r in rows:
        groups.setdefault(r[5], []).append(r)
    ids, wasted = [], 0
    for arr in groups.values():
        if len(arr) < 2:
            continue
        best = max(arr, key=lambda x: ((x[3] or 0) * (x[4] or 0), x[1] or 0, x[2] or 0))
        for x in arr:
            if x[0] != best[0]:
                ids.append(x[0])
        wasted += max(0, sum((x[1] or 0) for x in arr) - (best[1] or 0))
    return {'ok': True, 'ids': ids, 'groups': sum(1 for a in groups.values() if len(a) > 1), 'bytes': wasted}


def dup_groups():
    key = _DATA_VER
    cached = _DUP_CACHE.get('groups')
    if cached and cached[0] == key:
        return cached[1]
    con = connect()
    rows = con.execute('SELECT id,name,path,ext,media,size,mtime,w,h,sha,phash,cat,sub,loc FROM items').fetchall()
    cols = ['id', 'name', 'path', 'ext', 'media', 'size', 'mtime', 'w', 'h', 'sha', 'phash', 'cat', 'sub', 'loc']
    items = [dict(zip(cols, r)) for r in rows]

    def best_of(ids):
        return max(ids, key=lambda x: ((x.get('w') or 0) * (x.get('h') or 0), x.get('size') or 0, x.get('mtime') or 0))

    def pack(ids, kind, dist=0):
        chosen = best_of(ids)
        total = sum((x.get('size') or 0) for x in ids)
        return {'kind': kind, 'items': ids, 'best': chosen['id'], 'wasted': max(0, total - (chosen.get('size') or 0)),
                'distance': dist}
    exact = []
    by_sha = {}
    for x in items:
        if x['sha'] and not x['sha'].startswith('!'):
            by_sha.setdefault(x['sha'], []).append(x)
    for sha, arr in by_sha.items():
        if len(arr) > 1:
            exact.append(pack(arr, 'exact'))
    exact.sort(key=lambda g: g['wasted'], reverse=True)

    # 相似图：先按 sha 合并完全相同的文件，避免同一个文件在“完全重复”和“相似”里重复计算
    raw_imgs = [x for x in items if x['media'] == '图片' and x['phash']
                and 8 <= int(x['phash'], 16).bit_count() <= 56]
    reps = {}
    imgs = []
    for x in raw_imgs:
        if x['sha'] and not x['sha'].startswith('!'):
            cur = reps.get(x['sha'])
            if cur is None or ((x.get('size') or 0), (x.get('mtime') or 0)) > ((cur.get('size') or 0), (cur.get('mtime') or 0)):
                reps[x['sha']] = x
        else:
            imgs.append(x)
    imgs += list(reps.values())
    parent = list(range(len(imgs)))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a

    def union(a, b):
        ra, rb = find(a), find(b)
        if ra != rb:
            parent[rb] = ra
    band_buckets = [{} for _ in range(8)]
    for i, x in enumerate(imgs):
        v = int(x['phash'], 16)
        for b in range(8):
            band_buckets[b].setdefault((v >> (b * 8)) & 0xff, []).append(i)
    for bucket in band_buckets:
        for arr in bucket.values():
            if len(arr) < 2 or len(arr) > 350:
                continue
            for ai in range(len(arr)):
                for bi in range(ai + 1, len(arr)):
                    a, b = arr[ai], arr[bi]
                    if find(a) == find(b):
                        continue
                    if _hamming(imgs[a]['phash'], imgs[b]['phash']) <= 2:
                        union(a, b)
    clusters = {}
    for i in range(len(imgs)):
        clusters.setdefault(find(i), []).append(imgs[i])
    similar = []
    for arr in clusters.values():
        if len(arr) < 2 or len(arr) > 20:
            continue
        if all(x['sha'] for x in arr) and len(set(x['sha'] for x in arr)) == 1:
            continue
        similar.append(pack(arr, 'similar', min(_hamming(a['phash'], b['phash']) for a in arr for b in arr if a is not b)))
    similar.sort(key=lambda g: (len(g['items']), g['wasted']), reverse=True)
    result = {'exact': exact[:80], 'similar': similar[:80],
              'exact_count': len(exact), 'similar_count': len(similar),
              'wasted': sum(g['wasted'] for g in exact) + sum(g['wasted'] for g in similar)}
    con.close()
    _DUP_CACHE['groups'] = (key, result)
    return result


# ---------------- 内容索引（PDF/PPT 文本 + 图片 OCR） ----------------
CONTENT_JOB = {'running': False, 'phase': 'idle', 'done': 0, 'total': 0, 'msg': '', 't0': 0, 'ocr': False}
_OCR_ENGINE = None
_OCR_TRIED = False


def _content_set(**kw):
    CONTENT_JOB.update(kw)


def ocr_available():
    global _OCR_ENGINE, _OCR_TRIED
    if _OCR_TRIED:
        return _OCR_ENGINE is not None
    _OCR_TRIED = True
    try:
        from winrt.windows.media.ocr import OcrEngine
        from winrt.windows.globalization import Language
        eng = OcrEngine.try_create_from_language(Language('zh-Hans'))
        if eng is None:
            eng = OcrEngine.try_create_from_user_profile_languages()
        _OCR_ENGINE = eng
    except Exception:
        _OCR_ENGINE = None
    return _OCR_ENGINE is not None


def _clean_text(s):
    s = re.sub(r'\s+', ' ', s or '')
    s = re.sub(r'(?<=[\u4e00-\u9fff])\s+(?=[\u4e00-\u9fff])', '', s)
    return s.strip()


def ocr_file(path):
    if not ocr_available():
        return ''
    import asyncio
    from winrt.windows.storage import StorageFile, FileAccessMode
    from winrt.windows.graphics.imaging import BitmapDecoder

    async def run():
        f = await StorageFile.get_file_from_path_async(path)
        s = await f.open_async(FileAccessMode.READ)
        dec = await BitmapDecoder.create_async(s)
        bmp = await dec.get_software_bitmap_async()
        res = await _OCR_ENGINE.recognize_async(bmp)
        return res.text or ''

    try:
        # 截图 OCR 常在中英文/数字之间插空格；中文搜索不分词，直接去掉全部空白
        return re.sub(r'\s+', '', asyncio.run(run()))
    except Exception:
        return ''


def pdf_text(path):
    try:
        import pypdfium2 as pdfium
        out = []
        with _PDF_LOCK:
            pdf = pdfium.PdfDocument(path)
            try:
                for i in range(min(len(pdf), 30)):
                    page = textpage = None
                    try:
                        page = pdf[i]
                        textpage = page.get_textpage()
                        out.append(textpage.get_text_range())
                    except Exception:
                        pass
                    finally:
                        try:
                            if textpage is not None:
                                textpage.close()
                        except Exception:
                            pass
                        try:
                            if page is not None:
                                page.close()
                        except Exception:
                            pass
            finally:
                try:
                    pdf.close()
                except Exception:
                    pass
        return _clean_text(' '.join(out))
    except Exception:
        return ''


def pptx_text(path):
    try:
        from pptx import Presentation
        prs = Presentation(path)
        out = []
        for slide in prs.slides[:30]:
            for sh in slide.shapes:
                try:
                    if hasattr(sh, 'text') and sh.text:
                        out.append(sh.text)
                    if getattr(sh, 'has_table', False):
                        for row in sh.table.rows:
                            for cell in row.cells:
                                out.append(cell.text)
                except Exception:
                    pass
        return _clean_text(' '.join(out))
    except Exception:
        return ''


def docx_text(path):
    """不依赖 python-docx，直接读 docx 里的 word/document.xml。"""
    try:
        import zipfile
        import xml.etree.ElementTree as ET
        with zipfile.ZipFile(path) as z:
            xml = z.read('word/document.xml')
        root = ET.fromstring(xml)
        out = []
        for node in root.iter():
            if node.tag.endswith('}t') and node.text:
                out.append(node.text)
            elif node.tag.endswith('}tab'):
                out.append('\t')
            elif node.tag.endswith('}br'):
                out.append('\n')
        return _clean_text(' '.join(out))
    except Exception:
        return ''


def plain_text(path):
    for enc in ('utf-8', 'utf-8-sig', 'gb18030', 'utf-16'):
        try:
            with open(path, 'r', encoding=enc, errors='strict') as f:
                return _clean_text(f.read()[:200000])
        except Exception:
            continue
    return ''


MODEL_DIR = os.path.join(TOOLS, '_model')
if getattr(sys, 'frozen', False):
    mei = getattr(sys, '_MEIPASS', '')
    if mei:
        MODEL_DIR = os.path.join(mei, '_model')
VISION_MODEL = os.path.join(MODEL_DIR, 'mobilenetv2-7.onnx')
VISION_LABELS = os.path.join(MODEL_DIR, 'imagenet_classes.txt')
_VISION = {'tried': False, 'ok': False, 'msg': '', 'session': None, 'labels': []}

# ImageNet 常见类别的中文标签。只收“看得见、搜得到”的词，避免把相近类别乱贴。
_VISION_TAG_MAP = {
    # “人物”不再靠衣着/场景类 ImageNet 标签推断（会把机器人、海报误判成人），
    # 统一由下面的 YuNet 人脸检测决定。
    'joystick': '手柄', 'game controller': '手柄', 'computer mouse': '鼠标',
    'mouse': '老鼠', 'keyboard': '键盘', 'laptop': '笔记本电脑', 'notebook': '笔记本电脑',
    'desktop computer': '台式电脑', 'monitor': '显示器', 'screen': '屏幕',
    'television': '电视', 'cellular telephone': '手机', 'cellular phone': '手机',
    'remote control': '遥控器', 'headphone': '耳机', 'earphone': '耳机',
    'microphone': '麦克风', 'speaker': '音箱', 'camera': '相机', 'reflex camera': '相机',
    'lens': '镜头', 'printer': '打印机', 'router': '路由器', 'hard disc': '硬盘',
    'computer': '电脑', 'hand-held computer': '掌机', 'ipod': '播放器',
    'cd player': '播放器', 'radio': '收音机', 'projector': '投影仪',
    'power drill': '电钻', 'hammer': '锤子', 'screwdriver': '螺丝刀',
    'wrench': '扳手', 'vacuum': '吸尘器', 'fan': '风扇', 'air conditioner': '空调',
    'refrigerator': '冰箱', 'microwave': '微波炉', 'toaster': '烤面包机',
    'coffee maker': '咖啡机', 'blender': '搅拌机', 'kettle': '水壶',
    'bottle': '瓶子', 'cup': '杯子', 'mug': '马克杯', 'plate': '盘子',
    'bowl': '碗', 'fork': '叉子', 'knife': '刀', 'spoon': '勺子',
    'chopsticks': '筷子', 'banana': '香蕉', 'orange': '橙子', 'lemon': '柠檬',
    'strawberry': '草莓', 'apple': '苹果', 'pineapple': '菠萝',
    'watermelon': '西瓜', 'grape': '葡萄', 'peach': '桃子', 'pear': '梨',
    'pomegranate': '石榴', 'fig': '无花果', 'jackfruit': '菠萝蜜',
    'dragon fruit': '火龙果', 'mango': '芒果', 'coconut': '椰子',
    'avocado': '牛油果', 'broccoli': '西兰花', 'cabbage': '卷心菜',
    'carrot': '胡萝卜', 'cauliflower': '花椰菜', 'cucumber': '黄瓜',
    'mushroom': '蘑菇', 'pumpkin': '南瓜', 'tomato': '番茄', 'potato': '土豆',
    'sweet potato': '红薯', 'corn': '玉米', 'bell pepper': '甜椒',
    'onion': '洋葱', 'garlic': '大蒜', 'ginger': '姜', 'tea': '茶',
    'coffee': '咖啡', 'milk': '牛奶', 'honey': '蜂蜜', 'cake': '蛋糕',
    'bread': '面包', 'cookie': '饼干', 'doughnut': '甜甜圈', 'ice cream': '冰淇淋',
    'chocolate': '巧克力', 'candy': '糖果', 'popcorn': '爆米花',
    'pizza': '披萨', 'sandwich': '三明治', 'hotdog': '热狗',
    'hamburger': '汉堡', 'pretzel': '椒盐卷饼', 'cheese': '奶酪',
    'egg': '鸡蛋', 'salmon': '三文鱼', 'prawn': '虾', 'crab': '蟹',
    'lobster': '龙虾', 'cat': '猫', 'dog': '狗', 'bird': '鸟',
    'parrot': '鹦鹉', 'fish': '鱼', 'turtle': '龟', 'lizard': '蜥蜴',
    'snake': '蛇', 'spider': '蜘蛛', 'butterfly': '蝴蝶', 'bee': '蜜蜂',
    'ant': '蚂蚁', 'fly': '苍蝇', 'mosquito': '蚊子', 'cockroach': '蟑螂',
    'scorpion': '蝎子', 'dragonfly': '蜻蜓', 'ladybug': '瓢虫',
    'plant': '植物', 'flower': '花', 'tree': '树', 'leaf': '叶子',
    'fruit': '水果', 'vegetable': '蔬菜',
}


def vision_available():
    global _VISION
    if _VISION['tried']:
        return _VISION['ok']
    _VISION['tried'] = True
    try:
        if not os.path.exists(VISION_MODEL):
            _VISION['msg'] = '缺少视觉模型'
            return False
        import onnxruntime as ort
        _VISION['session'] = ort.InferenceSession(VISION_MODEL, providers=['CPUExecutionProvider'])
        with open(VISION_LABELS, 'r', encoding='utf-8', errors='replace') as f:
            _VISION['labels'] = ['background'] + [x.strip() for x in f if x.strip()]
        _VISION['ok'] = bool(_VISION['labels'])
        _VISION['msg'] = 'MobileNetV2 已就绪'
    except Exception as e:
        _VISION['msg'] = str(e)[:120]
        _VISION['ok'] = False
    return _VISION['ok']


def _vision_tag_for(label):
    low = (label or '').lower()
    for key, tag in _VISION_TAG_MAP.items():
        if key in low:
            return tag
    return ''


FACE_MODEL = os.path.join(MODEL_DIR, 'face_detection_yunet_2023mar.onnx')
_FACE = {'tried': False, 'ok': False, 'session': None, 'names': [], 'msg': ''}


def face_available():
    global _FACE
    if _FACE['tried']:
        return _FACE['ok']
    _FACE['tried'] = True
    try:
        if not os.path.exists(FACE_MODEL):
            _FACE['msg'] = '缺少人脸检测模型'
            return False
        import onnxruntime as ort
        _FACE['session'] = ort.InferenceSession(FACE_MODEL, providers=['CPUExecutionProvider'])
        _FACE['names'] = [o.name for o in _FACE['session'].get_outputs()]
        _FACE['ok'] = True
        _FACE['msg'] = 'YuNet 人脸检测已就绪'
    except Exception as e:
        _FACE['msg'] = str(e)[:120]
        _FACE['ok'] = False
    return _FACE['ok']


FACE_MIN_RATIO = 0.008  # 人脸框面积至少占画面 0.8%，过滤桌面图标/聊天头像等小脸
FACE_GENDER_MIN_RATIO = 0.018  # 太小的人脸不判男女：远景/全身照里的小孩容易被误判为成年女性


def face_detect(path, threshold=0.6):
    """返回图片中最可信的人脸分数、人脸框和 5 个关键点（均为 640 坐标）。"""
    if not face_available():
        return 0.0, None, None
    try:
        import numpy as np
        from PIL import Image, ImageOps
        im = Image.open(path)
        im = ImageOps.exif_transpose(im).convert('RGB').resize((640, 640))
        arr = np.asarray(im, dtype='float32')[:, :, ::-1]  # BGR，YuNet 训练输入
        arr = np.transpose(arr, (2, 0, 1))[None, ...]
        outs = _FACE['session'].run(None, {'input': arr})
        d = dict(zip(_FACE['names'], outs))
        best_score, best_box, best_kps, best_area = 0.0, None, None, 0.0
        for stride in (8, 16, 32):
            cls = d.get('cls_%d' % stride)
            obj = d.get('obj_%d' % stride)
            bbox = d.get('bbox_%d' % stride)
            kps = d.get('kps_%d' % stride)
            if cls is None or obj is None or bbox is None or kps is None:
                continue
            cls = np.clip(cls[0][:, 0], 0, 1)
            obj = np.clip(obj[0][:, 0], 0, 1)
            scores = np.sqrt(cls * obj)
            n = len(scores)
            if not n:
                continue
            cols = 640 // stride
            idx = np.arange(n)
            cx = (idx % cols + bbox[0][:, 0]) * stride
            cy = (idx // cols + bbox[0][:, 1]) * stride
            bw = np.exp(np.clip(bbox[0][:, 2], -10, 10)) * stride
            bh = np.exp(np.clip(bbox[0][:, 3], -10, 10)) * stride
            area = bw * bh
            for i in np.where(scores >= threshold)[0]:
                if area[i] > best_area:
                    best_area = float(area[i])
                    best_score = float(scores[i])
                    best_box = (float(cx[i] - bw[i] / 2), float(cy[i] - bh[i] / 2),
                                float(bw[i]), float(bh[i]))
                    pts = kps[0][i]
                    best_kps = [((float(pts[2 * p]) + (i % cols)) * stride,
                                 (float(pts[2 * p + 1]) + (i // cols)) * stride) for p in range(5)]
        if best_score and best_area < 640 * 640 * FACE_MIN_RATIO:
            return 0.0, best_box, best_kps
        return best_score, best_box, best_kps
    except Exception:
        return 0.0, None, None


def face_score(path):
    return face_detect(path)[0]


GENDER_MODEL = os.path.join(MODEL_DIR, 'genderage.onnx')
_GENDER = {'tried': False, 'ok': False, 'session': None, 'msg': ''}


def gender_available():
    global _GENDER
    if _GENDER['tried']:
        return _GENDER['ok']
    _GENDER['tried'] = True
    try:
        if not os.path.exists(GENDER_MODEL):
            _GENDER['msg'] = '缺少性别模型'
            return False
        import onnxruntime as ort
        _GENDER['session'] = ort.InferenceSession(GENDER_MODEL, providers=['CPUExecutionProvider'])
        _GENDER['ok'] = True
        _GENDER['msg'] = '性别识别已就绪'
    except Exception as e:
        _GENDER['msg'] = str(e)[:120]
        _GENDER['ok'] = False
    return _GENDER['ok']


def _align_face(im, kps):
    """用 YuNet 的 5 点做仿射对齐；这比直接按框裁剪更接近 genderage 的训练输入。"""
    import cv2
    import numpy as np
    src = np.array(kps, dtype='float32')
    # YuNet 顺序：右眼、左眼、鼻尖、右嘴角、左嘴角
    # ArcFace 目标顺序：画面左眼、画面右眼、鼻尖、画面左嘴角、画面右嘴角
    src = src[[0, 1, 2, 4, 3]]
    dst = np.array([[38.2946, 51.6963], [73.5318, 51.5014], [56.0252, 71.7366],
                    [41.5493, 92.3655], [70.7299, 92.2041]], dtype='float32') * 0.857142857
    mat, _ = cv2.estimateAffinePartial2D(src, dst, method=cv2.LMEDS)
    return cv2.warpAffine(np.asarray(im), mat, (96, 96), flags=cv2.INTER_LINEAR,
                          borderMode=cv2.BORDER_CONSTANT, borderValue=0)


def gender_of(path, box=None, kps=None, threshold=0.65):
    """对人脸框做性别分类，返回“女性/男性”；置信度不够返回空串。"""
    if not gender_available() or not box:
        return ''
    if box[2] * box[3] < 640 * 640 * FACE_GENDER_MIN_RATIO:
        return ''
    try:
        import numpy as np
        from PIL import Image, ImageOps
        im = ImageOps.exif_transpose(Image.open(path)).convert('RGB').resize((640, 640))
        if kps and len(kps) == 5:
            aligned = _align_face(im, kps)
            arr = np.asarray(aligned, dtype='float32')
        else:
            x, y, w, h = box
            mx, my = w * 0.15, h * 0.15
            crop = im.crop((max(0, int(x - mx)), max(0, int(y - my)),
                            min(640, int(x + w + mx)), min(640, int(y + h + my))))
            arr = np.asarray(crop.resize((96, 96)), dtype='float32')
        arr = np.transpose(arr, (2, 0, 1))[None, ...]
        out = _GENDER['session'].run(None, {'data': arr})[0][0]
        p = np.exp(out - out.max())
        p = p / p.sum()
        if float(p.max()) < threshold:
            return ''
        # 年龄输出是 0~1 的归一化值（×100 即岁数）；未成年只保留“人物”，不贴男女。
        if len(out) >= 3 and float(out[2]) < 0.18:
            return ''
        return '女性' if int(p.argmax()) == 0 else '男性'
    except Exception:
        return ''


_SCENE_KEYS = (
    'alp', 'valley', 'lakeside', 'seashore', 'cliff', 'geyser', 'promontory', 'sandbar',
    'volcano', 'castle', 'palace', 'lighthouse', 'church', 'monastery', 'barn', 'greenhouse',
    'boathouse', 'triumphal arch', 'suspension bridge', 'viaduct', 'dam', 'desert', 'forest',
    'mountain', 'street', 'pier', 'cave', 'waterfall', 'roof', 'garden', 'park',
)
_PROP_KEYS = (
    'joystick', 'game controller', 'computer mouse', 'keyboard', 'laptop', 'monitor', 'screen',
    'television', 'cellular telephone', 'remote control', 'headphone', 'camera', 'lens',
    'bottle', 'cup', 'mug', 'plate', 'bowl', 'fork', 'knife', 'spoon', 'chopsticks',
    'hammer', 'screwdriver', 'wrench', 'power drill', 'backpack', 'umbrella', 'sword',
    'shield', 'bow', 'arrow', 'dice', 'ball', 'toy', 'carton', 'packet', 'basket',
)


def _semantic_extra(path, tags, labels):
    """在原有视觉标签上补“角色/场景/道具/UI/特效/像素风”，用于素材分类。"""
    extra = []
    if any(t in tags for t in ('人物', '女性', '男性')):
        extra.append('角色')
    low = ' | '.join((labels or [])).lower()
    if any(k in low for k in _SCENE_KEYS):
        extra.append('场景')
    if any(k in low for k in _PROP_KEYS):
        extra.append('道具')
    try:
        from PIL import Image, ImageFilter
        ext = os.path.splitext(path)[1].lower()
        alpha = _alpha_of(path, ext)
        with Image.open(path) as im:
            im = im.convert('RGB')
            im.thumbnail((96, 96))
            cols = im.getcolors(512)
            ncolors = len(cols) if cols else 512
            edge = im.convert('L').filter(ImageFilter.FIND_EDGES)
            epx = list(edge.getdata())
            ed = sum(epx) / max(1, len(epx))
            hsv = im.convert('HSV')
            spx = [p[1] for p in hsv.getdata()]
            sat = sum(spx) / max(1, len(spx))
        if alpha and ncolors <= 64 and ed < 18:
            extra.append('UI')
        if alpha and sat > 0.45 and ed > 10:
            extra.append('特效')
        if ncolors <= 64 and ed > 28:
            extra.append('像素风')
    except Exception:
        pass
    out = []
    for t in extra:
        if t not in tags and t not in out:
            out.append(t)
    return out


def vision_tags(path):
    """本地 MobileNetV2 视觉标签：给图片贴“手柄/鼠标/茶/蜂蜜”这类能搜的标签。"""
    if not vision_available():
        return [], '视觉模型不可用'
    try:
        import numpy as np
        from PIL import Image, ImageOps
        im = Image.open(path)
        im = ImageOps.exif_transpose(im).convert('RGB')
        im.thumbnail((256, 256))
        w, h = im.size
        left = max(0, (w - 224) // 2)
        top = max(0, (h - 224) // 2)
        im = im.crop((left, top, left + 224, top + 224))
        im = im.resize((224, 224), Image.BILINEAR)
        arr = np.asarray(im, dtype='float32') / 255.0
        mean = np.array([0.485, 0.456, 0.406], dtype='float32')
        std = np.array([0.229, 0.224, 0.225], dtype='float32')
        arr = (arr - mean) / std
        arr = np.transpose(arr, (2, 0, 1))[None, ...]
        sess = _VISION['session']
        inp = sess.get_inputs()[0].name
        out = sess.run(None, {inp: arr})[0][0]
        out = np.exp(out - out.max())
        out = out / out.sum()
        top = out.argsort()[-6:][::-1]
        tags = []
        labels = []
        for idx in top:
            conf = float(out[idx])
            label = _VISION['labels'][int(idx)] if int(idx) < len(_VISION['labels']) else ''
            labels.append(label)
            tag = _vision_tag_for(label)
            if conf < (0.05 if tag == '人物' else 0.12):
                continue
            if tag and tag not in tags:
                tags.append(tag)
            if len(tags) >= 3:
                break
        score, box, kps = face_detect(path)
        if score >= 0.6:
            tags = [x for x in tags if x not in ('人物', '女性', '男性')]
            tags.insert(0, '人物')
            gender = gender_of(path, box, kps)
            if gender:
                tags.insert(0, gender)
        for t in _semantic_extra(path, tags, labels):
            if t not in tags:
                tags.append(t)
        return tags[:6], ''
    except Exception as e:
        return [], str(e)[:120]


FACE_JOB = {'running': False, 'done': 0, 'total': 0, 'found': 0, 'removed': 0,
            'phase': '', 'msg': '', 'stop': False, 't0': 0}


def start_face_scan(clean=False):
    """补/清洗“人物”标签：只跑 YuNet 人脸检测，不重做 OCR / 不重跑 MobileNet。"""
    if FACE_JOB.get('running'):
        return False
    FACE_JOB.update(running=True, done=0, total=0, found=0, removed=0,
                    phase='准备', msg='正在挑图片…', stop=False, t0=time.time(),
                    mode='clean' if clean else 'add')
    threading.Thread(target=_face_worker, args=(clean,), daemon=True).start()
    return True


def _face_worker(clean=False):
    _low_priority()
    con = None
    try:
        con = connect()
        if clean:
            rows = con.execute('SELECT id,path,auto_tags FROM items '
                               'WHERE media="图片" AND size<=25*1024*1024 '
                               'AND auto_tags LIKE "%人物%" '
                               'ORDER BY mtime DESC').fetchall()
        else:
            rows = con.execute('SELECT id,path,auto_tags FROM items '
                               'WHERE media="图片" AND size<=25*1024*1024 '
                               'AND (auto_tags IS NULL OR auto_tags NOT LIKE "%人物%") '
                               'ORDER BY mtime DESC').fetchall()
        total = len(rows)
        FACE_JOB.update(total=total, msg=('共 %d 张待复核' if clean else '共 %d 张待检测') % total)
        for i, (item_id, path, old_tags) in enumerate(rows, 1):
            if FACE_JOB.get('stop'):
                con.commit()
                FACE_JOB.update(running=False, phase='stopped', msg='已停止，进度已保存')
                return
            if os.path.exists(path):
                tags = [x for x in (old_tags or '').split(',') if x]
                score, box, kps = face_detect(path)
                if clean:
                    base = [x for x in tags if x not in ('人物', '女性', '男性')]
                    if score < 0.6:
                        if any(x in tags for x in ('人物', '女性', '男性')):
                            con.execute('UPDATE items SET auto_tags=? WHERE id=?',
                                        (','.join(base)[:500], item_id))
                            FACE_JOB['removed'] = FACE_JOB.get('removed', 0) + 1
                    else:
                        gender = gender_of(path, box, kps)
                        merged = ([gender] if gender else []) + ['人物'] + base
                        if merged != tags:
                            con.execute('UPDATE items SET auto_tags=? WHERE id=?',
                                        (','.join(merged)[:500], item_id))
                            if gender:
                                FACE_JOB['found'] = FACE_JOB.get('found', 0) + 1
                elif '人物' not in tags and score >= 0.6:
                    gender = gender_of(path, box, kps)
                    merged = ([gender] if gender else []) + ['人物'] + tags
                    con.execute('UPDATE items SET auto_tags=? WHERE id=?',
                                (','.join(merged)[:500], item_id))
                    FACE_JOB['found'] = FACE_JOB.get('found', 0) + 1
            if i % 20 == 0:
                con.commit()
                FACE_JOB.update(done=i, phase='复核中' if clean else '检测中',
                                msg=('已复核 %d/%d，移除误判 %d 张' if clean else '已检测 %d/%d，找出人物 %d 张')
                                % (i, total, FACE_JOB.get('removed', 0) if clean else FACE_JOB.get('found', 0)))
        con.commit()
        FACE_JOB.update(running=False, done=total, phase='ready',
                        msg=('复核完成，移除误判 %d 张' if clean else '人物检测完成，共补 %d 张')
                            % (FACE_JOB.get('removed', 0) if clean else FACE_JOB.get('found', 0)))
        bump_data()
    except Exception as e:
        FACE_JOB.update(running=False, phase='error', msg=str(e)[:200])
    finally:
        if con:
            try:
                con.close()
            except Exception:
                pass


def start_content(scope='smart'):
    if CONTENT_JOB.get('running'):
        return False
    CONTENT_JOB.update({'running': True, 'phase': '准备', 'done': 0, 'total': 0, 'msg': '正在挑文件…',
                        't0': time.time(), 'ocr': ocr_available(), 'stop': False})
    threading.Thread(target=_content_worker, args=(scope,), daemon=True).start()
    return True


def _content_worker(scope):
    _low_priority()
    con = None
    try:
        con = connect()
        docs = con.execute('SELECT id FROM items WHERE media="文档" AND (content_state=0 OR content_mtime<mtime)'
                           ' ORDER BY mtime DESC').fetchall()
        if scope == 'docs':
            imgs = []
        elif scope in ('all', 'auto'):
            limit = ' LIMIT 5000' if scope == 'auto' else ''
            imgs = con.execute('SELECT id FROM items WHERE media="图片" AND (content_state<>2 OR vision_state<>2)'
                               ' AND (content_state=0 OR content_mtime<mtime OR vision_state=0)'
                               ' AND size<=25*1024*1024 ORDER BY mtime DESC' + limit).fetchall()
        else:
            imgs = con.execute('SELECT id FROM items WHERE media="图片" AND (content_state<>2 OR vision_state<>2)'
                               ' AND (content_state=0 OR content_mtime<mtime OR vision_state=0)'
                               ' AND size<=25*1024*1024 AND cat IN ("截图","表情包","证照文档","品牌宣传","产品物料")'
                               ' ORDER BY mtime DESC LIMIT 3000').fetchall()
        ids = [r[0] for r in docs] + [r[0] for r in imgs]
        total = len(ids)
        _content_set(total=total, msg='共 %d 个文件待索引' % total)
        for i, item_id in enumerate(ids, 1):
            if CONTENT_JOB.get('stop'):
                _content_set(running=False, phase='stopped', msg='已停止，进度已保存')
                con.commit()
                return
            row = con.execute('SELECT path,media,ext,mtime FROM items WHERE id=?', (item_id,)).fetchone()
            text = ''
            state = 2
            auto_tags = ''
            vision_state = 0
            if row and os.path.exists(row[0]):
                path, media, ext, mtime = row
                try:
                    if ext == '.pdf':
                        text = pdf_text(path)
                    elif ext in ('.ppt', '.pptx'):
                        text = pptx_text(path) if ext == '.pptx' else ''
                    elif ext == '.docx':
                        text = docx_text(path)
                    elif ext in ('.txt', '.md', '.csv', '.json', '.html', '.htm', '.log'):
                        text = plain_text(path)
                    elif media == '图片':
                        if ocr_available():
                            text = ocr_file(path)
                        tags, verr = vision_tags(path)
                        auto_tags = ','.join(tags)
                        vision_state = 2 if not verr else 3
                        if not text and not auto_tags:
                            state = 3
                except Exception:
                    state = 3
                    vision_state = 3
            else:
                state = 3
                vision_state = 3
            con.execute('UPDATE items SET content=?,content_state=?,content_mtime=?,auto_tags=?,vision_state=? WHERE id=?',
                        (text[:20000], state, (row[3] if row else 0), auto_tags[:500], vision_state, item_id))
            if i % 10 == 0:
                con.commit()
                _content_set(done=i, phase='索引中', msg='正在读 %d/%d：%s' % (i, total, (row[1] if row else '')))
        con.commit()
        bump_data()
        _content_set(running=False, phase='ready', done=total, msg='内容索引完成')
    except Exception as e:
        _content_set(running=False, phase='error', msg=str(e))
    finally:
        if con:
            try:
                con.close()
            except Exception:
                pass


SEMANTIC_TAGS = {'角色', '场景', '道具', 'UI', '特效', '像素风'}
SEMANTIC_JOB = {'running': False, 'done': 0, 'total': 0, 'phase': '', 'msg': '',
                'stop': False, 't0': 0, 'found': 0}


def semantic_pending():
    con = connect()
    try:
        return con.execute("SELECT COUNT(*) FROM items WHERE media='图片' AND semantic_state=0 "
                           "AND size<=25*1024*1024").fetchone()[0]
    finally:
        con.close()


def start_semantic_scan():
    if SEMANTIC_JOB.get('running'):
        return False
    if not vision_available():
        SEMANTIC_JOB.update(running=False, phase='error', msg='视觉模型不可用：' + _VISION.get('msg', ''))
        return False
    SEMANTIC_JOB.update(running=True, done=0, total=0, found=0, phase='准备',
                        msg='正在挑图片…', stop=False, t0=time.time())
    threading.Thread(target=_semantic_worker, daemon=True).start()
    return True


def _semantic_worker():
    _low_priority()
    con = None
    try:
        con = connect()
        rows = con.execute("SELECT id,path,auto_tags FROM items "
                           "WHERE media='图片' AND semantic_state=0 AND size<=25*1024*1024 "
                           "ORDER BY mtime DESC").fetchall()
        total = len(rows)
        SEMANTIC_JOB.update(total=total, msg='共 %d 张待打标' % total)
        for i, (item_id, path, old_tags) in enumerate(rows, 1):
            if SEMANTIC_JOB.get('stop'):
                con.commit()
                SEMANTIC_JOB.update(running=False, phase='stopped', msg='已停止，进度已保存')
                return
            if os.path.exists(path):
                tags, err = vision_tags(path)
                if not err:
                    base = [x for x in (old_tags or '').split(',') if x and x not in SEMANTIC_TAGS]
                    merged = list(base)
                    for t in tags:
                        if t not in merged:
                            merged.append(t)
                    if merged != [x for x in (old_tags or '').split(',') if x]:
                        con.execute('UPDATE items SET auto_tags=?,semantic_state=1 WHERE id=?',
                                    (','.join(merged)[:500], item_id))
                        SEMANTIC_JOB['found'] = SEMANTIC_JOB.get('found', 0) + 1
                    else:
                        con.execute('UPDATE items SET semantic_state=1 WHERE id=?', (item_id,))
                else:
                    con.execute('UPDATE items SET semantic_state=2 WHERE id=?', (item_id,))
            else:
                con.execute('UPDATE items SET semantic_state=2 WHERE id=?', (item_id,))
            if i % 20 == 0:
                con.commit()
                SEMANTIC_JOB.update(done=i, phase='打标中',
                                    msg='已处理 %d/%d，更新 %d 张' % (i, total, SEMANTIC_JOB.get('found', 0)))
        con.commit()
        bump_data()
        SEMANTIC_JOB.update(running=False, done=total, phase='ready',
                            msg='语义标签完成，更新 %d 张' % SEMANTIC_JOB.get('found', 0))
    except Exception as e:
        SEMANTIC_JOB.update(running=False, phase='error', msg=str(e)[:200])
    finally:
        if con:
            try:
                con.close()
            except Exception:
                pass


# ---------------- 批量整理 ----------------
def _safe_seg(name, limit=80):
    s = re.sub(r'[\\/:*?"<>|\r\n\t]', '_', str(name or '')).strip(' .')
    return (s[:limit] or '未命名')


def _stamp():
    return time.strftime('%Y%m%d_%H%M%S', time.localtime())


def _touch_exported(ids):
    """导出/联系表完成后标记交付时间；数据库忙时不影响导出结果。"""
    try:
        con = connect(timeout=3)
        now = int(time.time())
        for iid in ids:
            con.execute('UPDATE items SET exported_at=? WHERE id=?', (now, iid))
        con.commit()
        con.close()
        bump_data()
    except Exception:
        pass


def _render_name(pattern, base, idx, ext, cat='', sub=''):
    n = str(idx).zfill(max(2, len(str(idx))))
    out = (pattern or '{name}').replace('{name}', base).replace('{n}', n)
    out = out.replace('{date}', time.strftime('%Y%m%d', time.localtime()))
    out = out.replace('{cat}', cat or '未分类').replace('{sub}', sub or '未分类')
    if '{ext}' in out:
        out = out.replace('{ext}', (ext or '').lstrip('.'))
    elif not os.path.splitext(out)[1] and ext:
        out += ext
    return _safe_seg(out, 120)


def _collection_rows(cid):
    con = connect()
    try:
        return con.execute(
            "SELECT id,name,path,ext,media,size,w,h,cat,sub,exported_at,"
            "(SELECT group_concat(t.name,'|') FROM item_tags it JOIN tags t ON t.id=it.tag_id "
            "WHERE it.item_id=items.id) tags "
            "FROM items WHERE id IN (SELECT item_id FROM collection_items WHERE collection_id=?) "
            "ORDER BY mtime DESC", (cid,)).fetchall()
    finally:
        con.close()


def api_collections(self):
    con = connect()
    rows = con.execute(
        "SELECT c.id,c.name,c.cover_id,c.created_at,c.updated_at,COUNT(ci.item_id) "
        "FROM collections c LEFT JOIN collection_items ci ON ci.collection_id=c.id "
        "GROUP BY c.id ORDER BY c.updated_at DESC,c.id DESC").fetchall()
    out = []
    for cid, name, cover, created, updated, n in rows:
        covers = [r[0] for r in con.execute(
            "SELECT item_id FROM collection_items WHERE collection_id=? "
            "ORDER BY added_at DESC LIMIT 4", (cid,)).fetchall()]
        if cover and cover not in covers:
            covers.insert(0, cover)
        out.append({'id': cid, 'name': name, 'n': n, 'covers': covers[:4],
                    'created_at': created or 0, 'updated_at': updated or 0})
    con.close()
    self._json({'collections': out})


def api_collection_create(self, name):
    name = (name or '').strip()
    if not 1 <= len(name) <= 40:
        self._json({'ok': False, 'msg': '集合名需为 1–40 个字'}, 400)
        return
    con = connect()
    now = int(time.time())
    con.execute('INSERT OR IGNORE INTO collections(name,created_at,updated_at) VALUES(?,?,?)',
                (name, now, now))
    row = con.execute('SELECT id FROM collections WHERE name=?', (name,)).fetchone()
    con.commit(); con.close()
    bump_data()
    self._json({'ok': True, 'id': row[0] if row else 0, 'name': name})


def api_collection_delete(self, cid):
    con = connect()
    con.execute('DELETE FROM collection_items WHERE collection_id=?', (cid,))
    con.execute('DELETE FROM collections WHERE id=?', (cid,))
    con.commit(); con.close()
    bump_data()
    self._json({'ok': True})


def api_collection_add(self, ids_s, name='', cid=0):
    ids = parse_ids(ids_s, 1000)
    if not ids:
        self._json({'ok': False, 'msg': '先选中素材'}, 400)
        return
    con = connect()
    now = int(time.time())
    if not cid:
        name = (name or '').strip()
        if not name:
            con.close(); self._json({'ok': False, 'msg': '集合名不能为空'}, 400); return
        con.execute('INSERT OR IGNORE INTO collections(name,created_at,updated_at) VALUES(?,?,?)',
                    (name, now, now))
        cid = con.execute('SELECT id FROM collections WHERE name=?', (name,)).fetchone()[0]
    n = 0
    for iid in ids:
        if con.execute('SELECT 1 FROM items WHERE id=?', (iid,)).fetchone():
            con.execute('INSERT OR IGNORE INTO collection_items(collection_id,item_id,added_at) VALUES(?,?,?)',
                        (cid, iid, now))
            n += 1
    cover = con.execute('SELECT item_id FROM collection_items WHERE collection_id=? ORDER BY added_at DESC LIMIT 1',
                        (cid,)).fetchone()
    if cover:
        con.execute('UPDATE collections SET updated_at=?,cover_id=? WHERE id=?',
                    (now, cover[0], cid))
    con.commit()
    name2 = con.execute('SELECT name FROM collections WHERE id=?', (cid,)).fetchone()[0]
    con.close()
    bump_data()
    self._json({'ok': True, 'id': cid, 'name': name2, 'count': n})


def api_collection_remove(self, ids_s, cid):
    ids = parse_ids(ids_s, 1000)
    if not ids:
        self._json({'ok': False, 'msg': '没有选中素材'}, 400)
        return
    con = connect()
    n = 0
    for iid in ids:
        n += con.execute('DELETE FROM collection_items WHERE collection_id=? AND item_id=?',
                         (cid, iid)).rowcount
    con.execute('UPDATE collections SET updated_at=? WHERE id=?', (int(time.time()), cid))
    con.commit(); con.close()
    bump_data()
    self._json({'ok': True, 'removed': n})


def api_collection_export(self, cid, dest='', pattern='{n}_{name}', keep_tree=0, flatten=0):
    rows = _collection_rows(cid)
    if not rows:
        self._json({'ok': False, 'msg': '集合里还没有素材'}, 400)
        return
    con = connect()
    cname = con.execute('SELECT name FROM collections WHERE id=?', (cid,)).fetchone()
    con.close()
    cname = cname[0] if cname else ('集合%d' % cid)
    root = (dest or '').strip().strip('"')
    if not root:
        root = os.path.join(EXPORT_DIR, _safe_seg(cname) + '_' + _stamp())
    elif not os.path.isabs(root):
        root = os.path.join(BASE, root)
    os.makedirs(root, exist_ok=True)
    pattern = (pattern or '{n}_{name}').strip()
    keep_tree = bool(keep_tree) and not flatten
    done, failed, before, after = [], [], 0, 0
    manifest = [['序号', '文件名', '原路径', '尺寸', '大小', '媒体', '分类', '标签']]
    for idx, r in enumerate(rows, 1):
        iid, name, path, ext, media, size, w, h, cat, sub, exported_at, tags = r
        if not path or not os.path.exists(path):
            failed.append({'id': iid, 'name': name, 'msg': '文件已不在原位'})
            continue
        folder = root
        if keep_tree:
            folder = os.path.join(root, _safe_seg(cat or '未分类'), _safe_seg(sub or '未分类'))
            os.makedirs(folder, exist_ok=True)
        base = os.path.splitext(name)[0]
        newname = _render_name(pattern, base, idx, ext or os.path.splitext(name)[1], cat, sub)
        target = _unique_target(folder, newname)
        try:
            shutil.copy2(path, target)
            st = os.stat(target)
            before += size or 0
            after += st.st_size
            done.append({'id': iid, 'name': os.path.basename(target), 'path': target})
            manifest.append([str(idx), os.path.basename(target), path,
                             ('%sx%s' % (w, h)) if w and h else '', size or 0,
                             media or '', cat or '', (tags or '').replace('|', ' ')]
                            )
        except Exception as e:
            failed.append({'id': iid, 'name': name, 'msg': '复制失败：' + str(e)[:80]})
    man = os.path.join(root, 'manifest.csv')
    try:
        with open(man, 'w', encoding='utf-8-sig', newline='') as f:
            import csv
            csv.writer(f).writerows(manifest)
    except Exception:
        man = ''
    if done:
        _touch_exported([x['id'] for x in done])
    self._json({'ok': bool(done), 'path': root, 'manifest': man, 'count': len(done),
                'failed': failed, 'bytes': after, 'saved': max(0, before - after)})


def _thumb_for_contact(item_id, path, mtime, media, ext):
    try:
        return thumb_for(item_id, path, mtime, media, ext)
    except Exception:
        return None


def api_contact_sheet(self, ids_s, cols=6, thumb=240, dest='', pdf=1):
    ids = parse_ids(ids_s, 300)
    if not ids:
        self._json({'ok': False, 'msg': '先选中素材'}, 400)
        return
    try:
        cols = max(2, min(10, int(cols)))
        thumb = max(120, min(420, int(thumb)))
    except ValueError:
        cols, thumb = 6, 240
    con = connect()
    rows = con.execute(
        "SELECT id,name,path,mtime,media,ext,w,h FROM items WHERE id IN (%s) ORDER BY mtime DESC"
        % ','.join(str(i) for i in ids)).fetchall()
    con.close()
    if not rows:
        self._json({'ok': False, 'msg': '没有可用素材'}, 400)
        return
    from PIL import Image, ImageDraw, ImageFont, ImageOps
    label_h = 42
    cell_w, cell_h = thumb + 14, thumb + label_h + 14
    margin = 20
    rows_n = math.ceil(len(rows) / cols)
    W = cols * cell_w + margin * 2
    H = rows_n * cell_h + margin * 2
    canvas = Image.new('RGB', (W, H), '#0d1017')
    draw = ImageDraw.Draw(canvas)
    font = None
    for fp in ('C:/Windows/Fonts/msyh.ttc', 'C:/Windows/Fonts/msyhbd.ttc', 'C:/Windows/Fonts/simhei.ttf'):
        try:
            font = ImageFont.truetype(fp, 14)
            break
        except Exception:
            continue
    if font is None:
        font = ImageFont.load_default()
    for i, (iid, name, path, mtime, media, ext, w, h) in enumerate(rows):
        x = margin + (i % cols) * cell_w
        y = margin + (i // cols) * cell_h
        draw.rounded_rectangle([x, y, x + cell_w - 4, y + cell_h - 4], radius=10, fill='#151a24', outline='#283043')
        tp = _thumb_for_contact(iid, path, mtime, media, ext)
        try:
            if tp and os.path.exists(tp):
                im = Image.open(tp).convert('RGBA')
            else:
                im = Image.open(path).convert('RGBA')
            im = ImageOps.contain(im, (thumb, thumb))
            bg = Image.new('RGBA', (thumb, thumb), (10, 13, 19, 255))
            bg.alpha_composite(im, ((thumb - im.width) // 2, (thumb - im.height) // 2))
            canvas.paste(bg.convert('RGB'), (x + 7, y + 7))
        except Exception:
            draw.rectangle([x + 7, y + 7, x + 7 + thumb, y + 7 + thumb], fill='#202737')
            draw.text((x + 14, y + thumb // 2), '预览失败', fill='#6f7a90', font=font)
        nm = name if len(name) <= 22 else name[:21] + '…'
        draw.text((x + 8, y + thumb + 12), nm, fill='#e6ebf5', font=font)
        meta = ('%sx%s · %s' % (w or '?', h or '?', media or ''))
        draw.text((x + 8, y + thumb + 28), meta[:24], fill='#8b93a8', font=font)
    root = (dest or '').strip().strip('"') or os.path.join(EXPORT_DIR, '联系表_' + _stamp())
    if not os.path.isabs(root):
        root = os.path.join(BASE, root)
    os.makedirs(root, exist_ok=True)
    png = _unique_target(root, 'contact_sheet.png')
    canvas.save(png, 'PNG')
    pdfp = ''
    if pdf:
        try:
            pdfp = _unique_target(root, 'contact_sheet.pdf')
            canvas.save(pdfp, 'PDF', resolution=150.0)
        except Exception:
            pdfp = ''
    _touch_exported([r[0] for r in rows])
    self._json({'ok': True, 'png': png, 'pdf': pdfp, 'count': len(rows), 'cols': cols, 'thumb': thumb})


def _rename_plan(ids, pattern, start, dest='', mode='rename', keep_tree=0):
    con = connect()
    plan = []
    for idx, item_id in enumerate(ids, start):
        r = con.execute('SELECT path,name,ext,cat,sub FROM items WHERE id=?', (item_id,)).fetchone()
        if not r:
            plan.append({'id': item_id, 'ok': False, 'msg': '索引里没有这条记录'})
            continue
        path, name, ext, cat, sub = r
        if not os.path.exists(path):
            plan.append({'id': item_id, 'ok': False, 'msg': '文件已不在原位'})
            continue
        newname = _render_name(pattern, os.path.splitext(name)[0], idx, ext, cat, sub)
        if mode == 'archive':
            folder = (dest or '').strip().strip('"')
            if not os.path.isabs(folder):
                folder = os.path.join(BASE, folder) if folder else EXPORT_DIR
            if keep_tree:
                folder = os.path.join(folder, _safe_seg(cat or '未分类'), _safe_seg(sub or '未分类'))
        else:
            folder = os.path.dirname(path)
        target = os.path.join(folder, newname)
        plan.append({'id': item_id, 'ok': True, 'old': name, 'old_path': path,
                     'name': newname, 'target': target,
                     'conflict': os.path.exists(target) and os.path.normcase(target) != os.path.normcase(path)})
    con.close()
    return plan


def api_batchrename_plan(self, ids_s, pattern, start=1, dest='', mode='rename', keep_tree=0):
    ids = parse_ids(ids_s, 300)
    try:
        start = max(1, int(start))
    except ValueError:
        start = 1
    plan = _rename_plan(ids, pattern, start, dest, mode, keep_tree)
    self._json({'ok': True, 'items': plan, 'conflicts': sum(1 for x in plan if x.get('conflict')),
                'invalid': sum(1 for x in plan if not x.get('ok'))})


def api_batch_rename(self, ids_s, pattern, start=1):
    ids = parse_ids(ids_s, 300)
    pattern = (pattern or '').strip()
    if not ids or not pattern:
        self._json({'ok': False, 'msg': '请选中文件并填写命名模板'}, 400)
        return
    try:
        start = max(1, int(start))
    except ValueError:
        start = 1
    con = connect()
    batch = _stamp() + '_' + uuid.uuid4().hex[:6]
    done, failed = [], []
    for idx, item_id in enumerate(ids, start):
        row = con.execute('SELECT path,name,ext,cat,sub FROM items WHERE id=?', (item_id,)).fetchone()
        if not row or not os.path.exists(row[0]):
            failed.append({'id': item_id, 'msg': '文件已不在原位'})
            continue
        path, old, ext, cat, sub = row
        new = _render_name(pattern, os.path.splitext(old)[0], idx, ext, cat, sub)
        folder = os.path.dirname(path)
        target = _unique_target(folder, new)
        try:
            os.rename(path, target)
        except OSError as e:
            failed.append({'id': item_id, 'name': old, 'msg': '重命名失败：' + str(e)})
            continue
        st = os.stat(target)
        n_ext = os.path.splitext(target)[1].lower()
        old_media = media_of(ext)
        new_media = media_of(n_ext)
        if new_media != old_media:
            con.execute('UPDATE items SET path=?,name=?,ext=?,media=?,size=?,mtime=?,cat=?,sub=?,'
                        'w=NULL,h=NULL,alpha=0,colors=\'\',dur=0,phash=\'\',hash_mtime=0,meta_state=0 WHERE id=?',
                        (target, os.path.basename(target), n_ext, new_media, st.st_size, int(st.st_mtime),
                         guess_cat(target, new_media), sub_of(target, new_media), item_id))
        else:
            con.execute('UPDATE items SET path=?,name=?,ext=?,size=?,mtime=?,cat=?,sub=? WHERE id=?',
                        (target, os.path.basename(target), n_ext, st.st_size, int(st.st_mtime),
                         guess_cat(target, new_media), sub_of(target, new_media), item_id))
        con.execute('INSERT INTO rename_log(batch,item_id,old_path,new_path,mode,ts) VALUES(?,?,?,?,?,?)',
                    (batch, item_id, path, target, 'rename', int(time.time())))
        done.append({'id': item_id, 'name': os.path.basename(target)})
    con.commit(); con.close()
    if done:
        bump_data()
        start_meta_index()
    self._json({'ok': True, 'renamed': len(done), 'failed': failed, 'batch': batch,
                'names': [d['name'] for d in done]})


def api_batch_archive(self, ids_s, dest, pattern='{n}_{name}', keep_tree=0):
    ids = parse_ids(ids_s, 300)
    dest = (dest or '').strip().strip('"')
    if not ids or not dest:
        self._json({'ok': False, 'msg': '请选中素材并填写归档目录'}, 400)
        return
    if not os.path.isabs(dest):
        dest = os.path.join(BASE, dest)
    plan = _rename_plan(ids, pattern, 1, dest, 'archive', keep_tree)
    readcon = connect()
    batch = _stamp() + '_' + uuid.uuid4().hex[:6]
    done, failed, logs = [], [], []
    manifest = [['序号', '文件名', '原路径', '尺寸', '大小', '媒体', '分类', '标签']]
    for idx, p in enumerate(plan, 1):
        if not p.get('ok'):
            failed.append(p); continue
        src, target = p['old_path'], p['target']
        os.makedirs(os.path.dirname(target), exist_ok=True)
        try:
            shutil.copy2(src, target)
        except Exception as e:
            failed.append({'id': p['id'], 'name': p['old'], 'msg': '复制失败：' + str(e)[:80]})
            continue
        st = os.stat(target)
        r = readcon.execute('SELECT media,size,w,h,cat,sub,'
                        '(SELECT group_concat(t.name,\'|\') FROM item_tags it JOIN tags t ON t.id=it.tag_id '
                        'WHERE it.item_id=items.id) FROM items WHERE id=?', (p['id'],)).fetchone()
        media, size, w, h, cat, sub, tags = r if r else ('', 0, 0, 0, '', '', '')
        logs.append((batch, p['id'], src, target, 'copy', int(time.time())))
        done.append({'id': p['id'], 'name': os.path.basename(target), 'path': target})
        manifest.append([str(idx), os.path.basename(target), src,
                         ('%sx%s' % (w, h)) if w and h else '', size or 0, media or '',
                         cat or '', (tags or '').replace('|', ' ')])
    readcon.close()
    if logs:
        con = connect()
        con.executemany('INSERT INTO rename_log(batch,item_id,old_path,new_path,mode,ts) VALUES(?,?,?,?,?,?)', logs)
        con.commit(); con.close()
    if done:
        _touch_exported([x['id'] for x in done])
    root = dest
    man = os.path.join(root, 'manifest.csv')
    try:
        with open(man, 'w', encoding='utf-8-sig', newline='') as f:
            import csv
            csv.writer(f).writerows(manifest)
    except Exception:
        man = ''
    self._json({'ok': bool(done), 'path': root, 'manifest': man, 'count': len(done),
                'failed': failed, 'batch': batch})


def api_batch_undo(self):
    con = connect()
    row = con.execute('SELECT batch FROM rename_log ORDER BY id DESC LIMIT 1').fetchone()
    if not row:
        con.close(); self._json({'ok': False, 'msg': '没有可撤销的批量操作'}, 404); return
    batch = row[0]
    rows = con.execute('SELECT id,item_id,old_path,new_path,mode FROM rename_log WHERE batch=? ORDER BY id DESC',
                       (batch,)).fetchall()
    restored = 0
    failed = []
    for _lid, iid, old, new, mode in rows:
        try:
            if mode == 'rename':
                if os.path.exists(new) and not os.path.exists(old):
                    os.rename(new, old)
                    con.execute('UPDATE items SET path=?,name=? WHERE id=?',
                                (old, os.path.basename(old), iid))
                    restored += 1
            elif mode == 'copy':
                if os.path.exists(new):
                    os.remove(new)
                    con.execute('UPDATE items SET exported_at=0 WHERE id=?', (iid,))
                    restored += 1
        except Exception as e:
            failed.append({'id': iid, 'msg': str(e)[:80]})
    con.execute('DELETE FROM rename_log WHERE batch=?', (batch,))
    con.commit(); con.close()
    bump_data()
    self._json({'ok': bool(restored), 'restored': restored, 'failed': failed, 'batch': batch})


def api_meta_export(self):
    con = connect()
    items = _meta_collect(con)
    con.close()
    out = {'format': 'assetdock-meta-v1', 'exported_at': int(time.time()), 'items': items}
    fn = os.path.join(EXPORT_DIR, '素材坞元数据_' + _stamp() + '.json')
    with open(fn, 'w', encoding='utf-8') as f:
        json.dump(out, f, ensure_ascii=False)
    self._json({'ok': True, 'path': fn, 'items': len(items)})


def api_meta_merge(self):
    d = self._json_body or {}
    items = d.get('items') or []
    if not isinstance(items, list):
        self._json({'ok': False, 'msg': '不是有效的元数据文件'}, 400)
        return
    con = connect()
    r = _meta_apply(con, items)
    con.commit(); con.close()
    bump_data()
    self._json({'ok': True, 'tags': r['tags'], 'fav': r['fav'],
                'collections': r['collections'], 'items': len(items)})


def api_batch_move(self, ids_s, dest, mkdir=0):
    ids = parse_ids(ids_s, 300)
    dest = (dest or '').strip().strip('"')
    if not ids or not dest:
        self._json({'ok': False, 'msg': '请选中文件并填写目标文件夹'}, 400)
        return
    if not os.path.isabs(dest):
        self._json({'ok': False, 'msg': '目标要填完整路径，例如 D:\\素材\\气球'}, 400)
        return
    if not os.path.isdir(dest):
        if mkdir:
            try:
                os.makedirs(dest, exist_ok=True)
            except OSError as e:
                self._json({'ok': False, 'msg': '无法创建目标目录：' + str(e)}, 400)
                return
        else:
            self._json({'ok': False, 'msg': '目标文件夹不存在'}, 400)
            return
    con = connect()
    done, failed = [], []
    for item_id in ids:
        row = con.execute('SELECT path,name FROM items WHERE id=?', (item_id,)).fetchone()
        if not row or not os.path.exists(row[0]):
            failed.append({'id': item_id, 'msg': '文件已不在原位'})
            continue
        path, name = row
        if os.path.normcase(os.path.dirname(path)) == os.path.normcase(dest):
            failed.append({'id': item_id, 'name': name, 'msg': '已经在这个目录里'})
            continue
        target = _unique_target(dest, name)
        try:
            shutil.move(path, target)
        except Exception as e:
            failed.append({'id': item_id, 'name': name, 'msg': '移动失败：' + str(e)})
            continue
        st = os.stat(target)
        media = media_of(os.path.splitext(target)[1])
        con.execute('UPDATE items SET path=?,name=?,size=?,mtime=?,loc=?,cat=?,sub=? WHERE id=?',
                    (target, os.path.basename(target), st.st_size, int(st.st_mtime), location_of(target),
                     guess_cat(target, media), sub_of(target, media), item_id))
        done.append({'id': item_id, 'name': os.path.basename(target), 'path': target})
    con.commit(); con.close()
    if done:
        bump_data()
    self._json({'ok': True, 'moved': len(done), 'failed': failed})


def api_batch_convert(self, ids_s, fmt='webp', quality=85, dest=''):
    ids = parse_ids(ids_s, 150)
    if not ids:
        self._json({'ok': False, 'msg': '没有选中图片'}, 400)
        return
    fmt = 'webp' if (fmt or '').lower() != 'jpg' else 'jpeg'
    try:
        quality = min(95, max(40, int(quality)))
    except ValueError:
        quality = 85
    out_root = (dest or '').strip().strip('"')
    if out_root and not os.path.isabs(out_root):
        self._json({'ok': False, 'msg': '输出目录要填完整路径'}, 400)
        return
    con = connect()
    done, failed, before, after = [], [], 0, 0
    from PIL import Image, ImageOps
    for item_id in ids:
        row = con.execute('SELECT path,name,media,size FROM items WHERE id=?', (item_id,)).fetchone()
        if not row or row[2] != '图片' or not os.path.exists(row[0]):
            failed.append({'id': item_id, 'msg': '不是可转换的图片或文件已丢失'})
            continue
        path, name, media, size = row
        try:
            folder = out_root or os.path.dirname(path)
            os.makedirs(folder, exist_ok=True)
            base = os.path.splitext(name)[0]
            target = _unique_target(folder, base + ('.jpg' if fmt == 'jpeg' else '.webp'))
            with Image.open(path) as im:
                im = ImageOps.exif_transpose(im)
                if fmt == 'webp':
                    if im.mode not in ('RGB', 'RGBA'):
                        im = im.convert('RGBA')
                    im.save(target, 'WEBP', quality=quality, method=4)
                else:
                    im = im.convert('RGB')
                    im.save(target, 'JPEG', quality=quality, optimize=True)
            old_size = os.path.getsize(path)
            new_size = os.path.getsize(target)
            st = os.stat(target)
            con.execute('INSERT INTO items(path,name,ext,media,size,mtime,loc,cat,sub,seen_run)'
                        ' VALUES(?,?,?,?,?,?,?,?,?,?) ON CONFLICT(path) DO UPDATE SET size=excluded.size,'
                        ' mtime=excluded.mtime,seen_run=excluded.seen_run',
                        (target, os.path.basename(target), os.path.splitext(target)[1].lower(), '图片',
                         new_size, int(st.st_mtime), location_of(target), guess_cat(target, '图片'),
                         sub_of(target, '图片'), int(time.time() * 1000)))
            before += old_size; after += new_size
            done.append({'id': item_id, 'name': os.path.basename(target), 'old': old_size, 'new': new_size})
        except Exception as e:
            failed.append({'id': item_id, 'name': name, 'msg': '转换失败：' + str(e)})
    con.commit(); con.close()
    if done:
        bump_data()
    self._json({'ok': True, 'converted': len(done), 'failed': failed, 'before': before, 'after': after,
                'saved': max(0, before - after)})




# ---------------- 格式转换 ----------------
CONVERT_JOB = {'running': False, 'phase': 'idle', 'total': 0, 'done': 0, 'ok': 0, 'failed': 0,
               'msg': '', 'results': [], 'errors': [], 'started': 0, 'ended': 0}
CONVERT_LOCK = threading.Lock()


def _cjob(**kw):
    with CONVERT_LOCK:
        CONVERT_JOB.update(kw)


def convert_status():
    with CONVERT_LOCK:
        return dict(CONVERT_JOB)


def _index_output(path, media):
    """把转换出来的新文件写进索引，界面不用重启也能看到。"""
    try:
        st = os.stat(path)
        con = connect()
        con.execute('INSERT INTO items(path,name,ext,media,size,mtime,loc,cat,sub,seen_run)'
                    ' VALUES(?,?,?,?,?,?,?,?,?,?) ON CONFLICT(path) DO UPDATE SET size=excluded.size,'
                    ' mtime=excluded.mtime,seen_run=excluded.seen_run',
                    (path, os.path.basename(path), os.path.splitext(path)[1].lower(), media,
                     st.st_size, int(st.st_mtime), location_of(path), guess_cat(path, media),
                     sub_of(path, media), int(time.time() * 1000)))
        con.commit()
        con.close()
        return True
    except Exception:
        return False


def _ppt_com_try(comtypes, src, out):
    """一次 COM 转换尝试：先找 WPS，找不到再找 PowerPoint。"""
    import comtypes.client
    app = None
    pres = None
    last = None
    try:
        for progid in ('KWPP.Application', 'PowerPoint.Application'):
            try:
                app = comtypes.client.CreateObject(progid, dynamic=True)
                # ReadOnly=True, Untitled=False, WithWindow=False：不弹窗，也不改动原文件
                pres = app.Presentations.Open(src, True, False, False)
                pres.SaveAs(out, 32)  # 32 = ppSaveAsPDF
                last = None
                break
            except Exception as e:
                last = e
                try:
                    if pres is not None:
                        pres.Close()
                except Exception:
                    pass
                pres = None
                try:
                    if app is not None:
                        app.Quit()
                except Exception:
                    pass
                app = None
    finally:
        try:
            if pres is not None:
                pres.Close()
        except Exception:
            pass
        try:
            if app is not None:
                app.Quit()
        except Exception:
            pass
    if last is not None:
        raise last


def _ppt_to_pdf_direct(src, out):
    """真正调用本机 WPS / PowerPoint 的 COM 接口；只在独立子进程里跑，避免干扰主程序。"""
    try:
        import comtypes
        import comtypes.client
    except Exception:
        raise RuntimeError('缺少 comtypes 组件，无法调用本机 PowerPoint/WPS')
    comtypes.CoInitialize()
    last = None
    try:
        # WPS 有时候会把 COM 服务搞成“服务器出现意外情况”，隔 3 秒换一个实例再来一次
        for attempt in range(2):
            try:
                _ppt_com_try(comtypes, src, out)
                last = None
                break
            except Exception as e:
                last = e
                if attempt == 0:
                    time.sleep(3)
    finally:
        try:
            comtypes.CoUninitialize()
        except Exception:
            pass
    if last is not None:
        s = str(last)
        if '-2147417851' in s or '服务器出现意外情况' in s:
            raise RuntimeError('这份 PPT 转不出来，文件可能已经损坏，用 WPS 直接打开看看')
        raise RuntimeError('PPT 转 PDF 失败（本机需安装 WPS 或 PowerPoint）：' + s[:180])
    if not os.path.exists(out) or os.path.getsize(out) <= 0:
        raise RuntimeError('PPT 导出后没有生成 PDF 文件')


def _ppt_to_pdf(src, out):
    """在主程序里用独立子进程调用 COM，失败不会拖垮素材坞，也不会留下 COM 状态。"""
    if os.environ.get('ASSETDOCK_PPT_CHILD') == '1':
        return _ppt_to_pdf_direct(src, out)
    log = out + '.log'
    try:
        if os.path.exists(log):
            os.remove(log)
    except Exception:
        pass
    if getattr(sys, 'frozen', False):
        cmd = [sys.executable, '--ppt2pdf', src, out]
    else:
        cmd = [sys.executable, os.path.abspath(__file__), '--ppt2pdf', src, out]
    env = os.environ.copy()
    env['ASSETDOCK_PPT_CHILD'] = '1'
    flags = 0
    if os.name == 'nt':
        flags = getattr(subprocess, 'CREATE_NO_WINDOW', 0x08000000)
    try:
        r = subprocess.run(cmd, env=env, capture_output=True, text=True, timeout=240,
                           creationflags=flags)
    except subprocess.TimeoutExpired:
        raise RuntimeError('PPT 转 PDF 超时（文件太大或 WPS/PowerPoint 没有响应）')
    if r.returncode == 0 and os.path.exists(out) and os.path.getsize(out) > 0:
        try:
            os.remove(log)
        except Exception:
            pass
        return
    detail = ''
    try:
        if os.path.exists(log):
            with open(log, 'r', encoding='utf-8', errors='ignore') as f:
                detail = f.read().strip()
            os.remove(log)
    except Exception:
        pass
    if not detail:
        detail = (r.stderr or r.stdout or '').strip()[-240:]
    raise RuntimeError(detail or 'PPT 转 PDF 失败（本机需安装 WPS 或 PowerPoint）')


def _pdf_to_images(pdf_path, folder, base, fmt, dpi):
    import pypdfium2 as pdfium
    outs = []
    scale = max(72.0, min(600.0, float(dpi or 200))) / 72.0
    # pdfium 不是线程安全的，和封面渲染共用同一把锁
    with _PDF_LOCK:
        pdf = pdfium.PdfDocument(pdf_path)
        try:
            n = len(pdf)
            if n <= 0:
                raise RuntimeError('PDF 里没有页面')
            for i in range(n):
                page = pdf[i]
                try:
                    im = page.render(scale=scale).to_pil()
                    if fmt == 'jpg':
                        im = im.convert('RGB')
                        target = _unique_target(folder, '%s_第%02d页.jpg' % (base, i + 1))
                        im.save(target, 'JPEG', quality=92, optimize=True)
                    else:
                        target = _unique_target(folder, '%s_第%02d页.png' % (base, i + 1))
                        im.save(target, 'PNG', optimize=True)
                    outs.append(target)
                finally:
                    page.close()
        finally:
            pdf.close()
    return outs


def _flatten_rgb(im):
    """透明图转 JPG/PDF 时铺白底，避免透明区域变成黑色。"""
    from PIL import Image
    if ('A' in im.getbands()) or im.mode in ('P', 'LA'):
        rgba = im.convert('RGBA')
        bg = Image.new('RGB', rgba.size, (255, 255, 255))
        bg.paste(rgba, mask=rgba.getchannel('A'))
        return bg
    return im.convert('RGB')


def _image_to_pdf(path, target):
    from PIL import Image, ImageOps
    with Image.open(path) as im:
        im = ImageOps.exif_transpose(im)
        _flatten_rgb(im).save(target, 'PDF', resolution=150.0, quality=92)


def _images_to_pdf(paths, target):
    from PIL import Image, ImageOps
    imgs = []
    try:
        for p in paths:
            with Image.open(p) as im:
                imgs.append(_flatten_rgb(ImageOps.exif_transpose(im)).copy())
        imgs[0].save(target, 'PDF', save_all=True, append_images=imgs[1:],
                     resolution=150.0, quality=92)
    finally:
        for im in imgs:
            try:
                im.close()
            except Exception:
                pass


def _convert_one(path, name, ext, media, target, dpi, dest):
    """单个源文件转换，返回输出文件列表；失败抛异常。"""
    folder = dest or os.path.dirname(path)
    os.makedirs(folder, exist_ok=True)
    base = os.path.splitext(name)[0]
    ext = (ext or '').lower()

    if ext in ('.ppt', '.pptx'):
        if target == 'pdf':
            out = _unique_target(folder, base + '.pdf')
            _ppt_to_pdf(path, out)
            return [out]
        tmpdir = tempfile.mkdtemp(prefix='assetdock_ppt_')
        try:
            tmp_pdf = os.path.join(tmpdir, 'slides.pdf')
            _ppt_to_pdf(path, tmp_pdf)
            return _pdf_to_images(tmp_pdf, folder, base, target, dpi)
        finally:
            shutil.rmtree(tmpdir, ignore_errors=True)

    if ext == '.pdf':
        if target == 'pdf':
            raise RuntimeError('PDF 不需要再转 PDF')
        return _pdf_to_images(path, folder, base, target, dpi)

    if media == '图片':
        if target == 'pdf':
            out = _unique_target(folder, base + '.pdf')
            _image_to_pdf(path, out)
            return [out]
        from PIL import Image, ImageOps
        with Image.open(path) as im:
            im = ImageOps.exif_transpose(im)
            if target == 'jpg':
                out = _unique_target(folder, base + '.jpg')
                _flatten_rgb(im).save(out, 'JPEG', quality=92, optimize=True)
            else:
                out = _unique_target(folder, base + '.png')
                if im.mode not in ('RGB', 'RGBA'):
                    im = im.convert('RGBA')
                im.save(out, 'PNG', optimize=True)
            return [out]

    raise RuntimeError('这个格式暂不支持转换')


def _convert_worker(rows, target, dpi, dest):
    total = len(rows)
    ok = failed = 0
    results, errors = [], []
    n_pre = 0
    try:
        # 多张图片转 PDF：合成一个文件，方便直接发出去
        if target == 'pdf':
            pics = [r for r in rows if r[4] == '图片']
            if len(pics) > 1:
                folder = dest or os.path.dirname(pics[0][1])
                os.makedirs(folder, exist_ok=True)
                name = '图片合集_' + time.strftime('%Y%m%d_%H%M%S') + '.pdf'
                out = _unique_target(folder, name)
                try:
                    _images_to_pdf([r[1] for r in pics], out)
                    _index_output(out, '文档')
                    ok += len(pics)
                    results.append({'id': 0, 'name': os.path.basename(out), 'path': out, 'n': len(pics)})
                except Exception as e:
                    failed += len(pics)
                    errors.append({'name': '图片合并 PDF', 'msg': str(e)[:180]})
                rows = [r for r in rows if r[4] != '图片']
                n_pre = len(pics)
                total = n_pre + len(rows)

        for idx, (item_id, path, name, ext, media) in enumerate(rows, 1):
            _cjob(msg='正在处理 %d/%d：%s' % (n_pre + idx, total, name), done=n_pre + idx - 1)
            try:
                outs = _convert_one(path, name, ext, media, target, dpi, dest)
                for out in outs:
                    _index_output(out, '图片' if out.lower().endswith(('.png', '.jpg', '.jpeg', '.webp')) else '文档')
                ok += 1
                results.append({'id': item_id, 'name': name, 'outs': [os.path.basename(x) for x in outs],
                                'n': len(outs), 'path': outs[0] if outs else ''})
                if len(results) > 200:
                    results = results[-200:]
            except Exception as e:
                failed += 1
                errors.append({'name': name, 'msg': str(e)[:180]})
                if len(errors) > 200:
                    errors = errors[-200:]
        done = total
        msg = '完成：成功 %d 项，失败 %d 项' % (ok, failed)
        if errors:
            msg += '；' + errors[0]['msg']
        _cjob(running=False, phase='done', done=done, ok=ok, failed=failed, msg=msg,
              results=results, errors=errors, ended=time.time())
        if ok:
            bump_data()
    except Exception as e:
        _cjob(running=False, phase='error', msg='转换任务异常：' + str(e)[:200], ended=time.time())
    finally:
        # 兜底：异常路径也要释放 running，避免以后一直转不了
        if CONVERT_JOB.get('running'):
            _cjob(running=False, phase='error', msg='转换任务意外结束', ended=time.time())


def start_convert(ids, target, dpi=200, dest=''):
    target = (target or '').lower()
    if target not in ('pdf', 'png', 'jpg'):
        return False, '目标格式只支持 PDF / PNG / JPG'
    if isinstance(ids, (list, tuple)):
        try:
            ids = [int(x) for x in ids][:300]
        except (TypeError, ValueError):
            return False, '选中的文件编号不正确'
    else:
        ids = parse_ids(str(ids), 300)
    if not ids:
        return False, '先选中要转换的文件'
    dest = (dest or '').strip().strip('"')
    if dest and not os.path.isabs(dest):
        return False, '输出目录要填完整路径'
    with CONVERT_LOCK:
        if CONVERT_JOB.get('running'):
            return False, '已有一个转换任务在跑，等它完成再试'
        CONVERT_JOB.update({'running': True, 'phase': 'running', 'total': len(ids), 'done': 0,
                            'ok': 0, 'failed': 0, 'msg': '准备中…', 'results': [], 'errors': [],
                            'started': time.time(), 'ended': 0})
    con = connect()
    rows = []
    for i in ids:
        r = con.execute('SELECT id,path,name,ext,media FROM items WHERE id=?', (i,)).fetchone()
        if r and os.path.exists(r[1]):
            rows.append(r)
    con.close()
    if not rows:
        _cjob(running=False, phase='error', msg='选中的文件都已不在原位')
        return False, '选中的文件都已不在原位'
    t = threading.Thread(target=_convert_worker, args=(rows, target, dpi, dest), daemon=True)
    t.start()
    return True, '已开始转换 %d 项' % len(rows)


def watermark_remove_file(path, name, mask_s, radius=4):
    """按涂抹遮罩做本地 inpaint，返回新副本路径；不覆盖原图。"""
    import numpy as np
    import cv2
    from PIL import Image, ImageOps
    raw = mask_s.split(',', 1)[-1] if ',' in mask_s else mask_s
    mimg = Image.open(io.BytesIO(base64.b64decode(raw))).convert('L')
    with Image.open(path) as src:
        src = ImageOps.exif_transpose(src)
        has_alpha = ('A' in src.getbands()) or src.mode in ('P', 'LA')
        rgba = src.convert('RGBA') if has_alpha else None
        rgb = src.convert('RGB')
        w, h = rgb.size
        if mimg.size != (w, h):
            mimg = mimg.resize((w, h), Image.BILINEAR)
        m = np.array(mimg, dtype=np.uint8)
        m = np.where(m > 18, 255, 0).astype(np.uint8)
        if int(m.sum()) == 0:
            raise RuntimeError('还没有涂抹水印区域')
        radius = max(1, min(12, int(radius or 4)))
        if radius > 2:
            m = cv2.dilate(m, np.ones((3, 3), np.uint8), iterations=max(1, radius // 2))
        bgr = cv2.cvtColor(np.array(rgb), cv2.COLOR_RGB2BGR)
        fixed = cv2.inpaint(bgr, m, radius, cv2.INPAINT_TELEA)
        out_img = Image.fromarray(cv2.cvtColor(fixed, cv2.COLOR_BGR2RGB))
        if rgba is not None:
            out_img.putalpha(rgba.getchannel('A'))
        folder = os.path.dirname(path)
        base = os.path.splitext(name)[0]
        target = _unique_target(folder, base + '_去水印.png')
        out_img.save(target, 'PNG', optimize=True)
    return target


def _wm_auto_mask(rgb, strength=3):
    """自动找“半透明浅色/深色文字 + 角标”候选区，返回像素遮罩和候选框。

    只做保守检测：低饱和、局部对比强的细笔画，横向合并成文字行；找不到就明确失败，
    不用大面积涂抹冒充成功。复杂彩色 logo 可能识别不到，可提高识别强度再试。
    """
    import numpy as np
    import cv2
    h, w = rgb.shape[:2]
    scale = min(1.0, 1800.0 / max(1, max(h, w)))
    if scale < 1:
        small = cv2.resize(rgb, (max(1, int(w * scale)), max(1, int(h * scale))), interpolation=cv2.INTER_AREA)
    else:
        small = rgb
    sh, sw = small.shape[:2]
    gray = cv2.cvtColor(small, cv2.COLOR_RGB2GRAY)
    hsv = cv2.cvtColor(small, cv2.COLOR_RGB2HSV)
    k = cv2.getStructuringElement(cv2.MORPH_ELLIPSE, (9, 9))
    tophat = cv2.morphologyEx(gray, cv2.MORPH_TOPHAT, k)
    blackhat = cv2.morphologyEx(gray, cv2.MORPH_BLACKHAT, k)
    contrast = cv2.max(tophat, blackhat)
    thr = (45, 36, 28, 21, 15)[max(1, min(5, int(strength))) - 1]
    # 半透明白字/深字：用局部均值差补足笔画内部（tophat 往往只抓到边缘，容易残留鬼影）
    sigma = max(5, min(sh, sw) / 45.0)
    local = cv2.GaussianBlur(gray, (0, 0), sigma)
    bright_diff = gray.astype(np.int16) - local.astype(np.int16)
    dark_diff = local.astype(np.int16) - gray.astype(np.int16)
    white_px = (hsv[:, :, 1] < 72) & (hsv[:, :, 2] > 150)
    dark_px = (hsv[:, :, 1] < 72) & (hsv[:, :, 2] < 105)
    cand = (((tophat > thr * 0.45) | (bright_diff > 9)) & white_px) | \
           (((blackhat > thr * 0.45) | (dark_diff > 9)) & dark_px)
    # 先在“笔画级”连通域上过滤，再按同一行/相近字高聚成文字块。
    # 直接横向膨胀会把文字和背景纹理连成巨大连通域，反而漏掉真正的水印。
    raw = cand.astype(np.uint8)
    n, labels, stats, cents = cv2.connectedComponentsWithStats(raw, 8)
    letters = []
    for i in range(1, n):
        x, y, bw, bh, area = [int(v) for v in stats[i]]
        if bw < 2 or bh < 2 or area < 8:
            continue
        if bw > sw * 0.60 or bh > sh * 0.60:
            continue
        fill = float(area) / max(1, bw * bh)
        if fill < 0.06:
            continue
        roi_c = contrast[y:y + bh, x:x + bw]
        roi_m = raw[y:y + bh, x:x + bw].astype(bool)
        sm = float(roi_c[roi_m].mean()) if roi_m.any() else 0.0
        score = sm * math.sqrt(max(1, area)) * (0.65 + 0.35 * fill)
        letters.append((score, x, y, bw, bh, area))
    letters.sort(key=lambda z: (z[2] + z[4] / 2, z[1]))
    used = [False] * len(letters)
    clusters = []
    for i, seed in enumerate(letters):
        if used[i]:
            continue
        used[i] = True
        stack = [i]
        group = [seed]
        while stack:
            cur = stack.pop()
            _, cx, cy, cw, ch, ca = letters[cur]
            for j, l in enumerate(letters):
                if used[j]:
                    continue
                _, x, y, bw, bh, area = l
                cy1 = cy + ch / 2
                cy2 = y + bh / 2
                gap_y = max(4, int(min(ch, bh) * 0.75))
                gap_x = max(10, int(max(ch, bh) * 1.35))
                if abs(cy1 - cy2) <= gap_y and not (x > cx + cw + gap_x or x + bw + gap_x < cx):
                    used[j] = True
                    stack.append(j)
                    group.append(l)
        gx = min(z[1] for z in group)
        gy = min(z[2] for z in group)
        gx2 = max(z[1] + z[3] for z in group)
        gy2 = max(z[2] + z[4] for z in group)
        bw, bh = gx2 - gx, gy2 - gy
        if bw < 18 or bh < 6:
            continue
        if bw > sw * 0.96 or bh > sh * 0.30:
            continue
        if bw / max(1, bh) < 1.5 or bw / max(1, bh) > 22:
            continue
        garea = sum(z[5] for z in group)
        fill = float(garea) / max(1, bw * bh)
        if fill < 0.10 or fill > 0.62:
            continue
        score = sum(z[0] for z in group) * (0.70 + 0.30 * fill)
        clusters.append((score, gx, gy, bw, bh))
    clusters.sort(reverse=True)
    # 只取最像水印的候选，并把同一行的邻近块再合并一次
    chosen = []
    for b in clusters[:36]:
        _, x, y, bw, bh = b
        merged = False
        for j, c in enumerate(chosen):
            cx, cy, cw, ch = c[1], c[2], c[3], c[4]
            gap = max(10, int(min(bh, ch) * 0.55))
            if not (x > cx + cw + gap or x + bw + gap < cx
                    or y > cy + ch + max(3, gap // 3) or y + bh + max(3, gap // 3) < cy):
                nx, ny = min(x, cx), min(y, cy)
                nx2, ny2 = max(x + bw, cx + cw), max(y + bh, cy + ch)
                chosen[j] = (max(c[0], b[0]), nx, ny, nx2 - nx, ny2 - ny)
                merged = True
                break
        if not merged:
            chosen.append(b)
        if len(chosen) >= 18:
            break
    mask_small = np.zeros((sh, sw), np.uint8)
    for _, x, y, bw, bh in chosen:
        # 用候选笔画的“文字行带”做整段填充：把字间空隙一起盖住，避免半透明字留下鬼影。
        roi = raw[y:y + bh, x:x + bw]
        rows = roi.sum(axis=1)
        cols = roi.sum(axis=0)
        thr_row = max(2, int(bw * 0.012))
        thr_col = max(1, int(bh * 0.02))
        ys = [i for i, v in enumerate(rows) if v >= thr_row]
        xs = [i for i, v in enumerate(cols) if v >= thr_col]
        if not ys or not xs:
            continue
        # 找连续行段，取候选像素最多的一段，避免把邻近背景边缘算进来
        runs, cur = [], [ys[0]]
        for v in ys[1:]:
            if v == cur[-1] + 1:
                cur.append(v)
            else:
                runs.append(cur); cur = [v]
        runs.append(cur)
        run = max(runs, key=lambda r: rows[r].sum())
        y1, y2 = y + run[0], y + run[-1] + 1
        x1, x2 = x + min(xs), x + max(xs) + 1
        mask_small[max(0, y1 - 2):min(sh, y2 + 2), max(0, x1 - 2):min(sw, x2 + 2)] = 255
    # 外扩盖住抗锯齿边缘
    dil = 1 + max(0, int(strength) - 3)
    mask_small = cv2.dilate(mask_small, cv2.getStructuringElement(cv2.MORPH_ELLIPSE, (5, 5)), iterations=dil)
    if not mask_small.any():
        return np.zeros((h, w), np.uint8), []
    # 笔画外扩，盖住抗锯齿边缘；按强度微调
    dil = 2 + max(0, int(strength) - 3)
    mask_small = cv2.dilate(mask_small, cv2.getStructuringElement(cv2.MORPH_ELLIPSE, (5, 5)), iterations=dil)
    if scale < 1:
        mask = cv2.resize(mask_small, (w, h), interpolation=cv2.INTER_NEAREST)
    else:
        mask = mask_small
    return mask, chosen


def watermark_auto_file(path, name, strength=3, radius=5):
    """一键去水印：自动识别候选区域后 inpaint，生成新副本，不覆盖原图。"""
    import numpy as np
    import cv2
    from PIL import Image, ImageOps
    with Image.open(path) as src:
        src = ImageOps.exif_transpose(src)
        has_alpha = ('A' in src.getbands()) or src.mode in ('P', 'LA')
        rgba = src.convert('RGBA') if has_alpha else None
        rgb = src.convert('RGB')
        arr = np.array(rgb)
        mask, boxes = _wm_auto_mask(arr, strength)
        if not mask.any():
            raise RuntimeError('没有识别到明显水印，可把识别强度调高再试')
        ratio = float((mask > 0).sum()) / max(1, mask.size)
        if ratio > 0.22:
            raise RuntimeError('识别区域过大（%.0f%%），可能误伤画面，请把强度调低' % (ratio * 100))
        radius = max(2, min(10, int(radius or 5)))
        bgr = cv2.cvtColor(arr, cv2.COLOR_RGB2BGR)
        fixed = cv2.inpaint(bgr, mask, radius, cv2.INPAINT_TELEA)
        out_img = Image.fromarray(cv2.cvtColor(fixed, cv2.COLOR_BGR2RGB))
        if rgba is not None:
            out_img.putalpha(rgba.getchannel('A'))
        folder = os.path.dirname(path)
        base = os.path.splitext(name)[0]
        target = _unique_target(folder, base + '_去水印.png')
        out_img.save(target, 'PNG', optimize=True)
    return target, int((mask > 0).sum()), len(boxes)



DISCOVER_KIND = {'image': '图片', 'video': '视频', 'audio': '音频', 'doc': '文档'}
DISCOVER_DL_IMAGE = {'.jpg', '.jpeg', '.png', '.webp', '.gif', '.bmp', '.tif', '.tiff', '.avif'}
DISCOVER_DL_VIDEO = {'.mp4', '.webm', '.mov', '.mkv', '.avi', '.m4v', '.flv'}
DISCOVER_DL_AUDIO = {'.mp3', '.wav', '.m4a', '.ogg', '.flac', '.aac', '.opus'}
DISCOVER_DL_DOC = {'.pdf', '.ppt', '.pptx'}
DISCOVER_SAFE_EXT = DISCOVER_DL_IMAGE | DISCOVER_DL_VIDEO | DISCOVER_DL_AUDIO | DISCOVER_DL_DOC
DISCOVER_CTYPE_EXT = {
    'image/jpeg': '.jpg', 'image/png': '.png', 'image/webp': '.webp', 'image/gif': '.gif',
    'image/bmp': '.bmp', 'image/tiff': '.tif', 'image/avif': '.avif',
    'video/mp4': '.mp4', 'video/webm': '.webm', 'video/quicktime': '.mov',
    'video/x-matroska': '.mkv', 'video/x-msvideo': '.avi',
    'audio/mpeg': '.mp3', 'audio/wav': '.wav', 'audio/x-wav': '.wav',
    'audio/mp4': '.m4a', 'audio/ogg': '.ogg', 'audio/flac': '.flac',
    'application/pdf': '.pdf',
}

DISCOVER_SOURCES = [
    {'key': 'bing', 'name': 'Bing 图片', 'kinds': ['图片'],
     'note': '搜索引擎结果，覆盖广；版权状态未知，下载前请自行确认授权'},
    {'key': 'arxiv', 'name': 'arXiv', 'kinds': ['文档'],
     'note': '公开论文预印本，可直接下载 PDF'},
    {'key': 'openalex', 'name': 'OpenAlex', 'kinds': ['文档'],
     'note': '开放获取论文，优先取 PDF 直链'},
]


def _clean_discover_quarantine():
    """隔离区超过 24 小时的残留下载自动清掉，避免占空间。"""
    try:
        now = time.time()
        for ent in os.scandir(DISCOVER_QUAR):
            if ent.is_dir() and now - ent.stat().st_mtime > 86400:
                shutil.rmtree(ent.path, ignore_errors=True)
    except Exception:
        pass


def _discover_job(**kw):
    with DISCOVER_LOCK:
        DISCOVER_JOB.update(kw)


def discover_status():
    with DISCOVER_LOCK:
        return dict(DISCOVER_JOB)


def _host_private(host):
    h = (host or '').strip().strip('[]').lower().rstrip('.')
    if not h:
        return True
    if h in ('localhost', 'localhost.localdomain') or h.endswith('.local') or h.endswith('.localhost'):
        return True
    try:
        ip = ipaddress.ip_address(h)
        return bool(ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved
                    or ip.is_multicast or ip.is_unspecified)
    except ValueError:
        pass
    try:
        infos = socket.getaddrinfo(h, None)
    except Exception:
        return True
    for fam, _, _, _, sockaddr in infos:
        try:
            ip = ipaddress.ip_address(sockaddr[0])
        except Exception:
            continue
        if (ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved
                or ip.is_multicast or ip.is_unspecified):
            return True
    return False


def _safe_remote_url(url, allow_private=None):
    """只允许 http/https 公网地址，挡住 localhost / 内网 / 云元数据地址（SSRF）。"""
    u = (url or '').strip()
    if not u:
        raise ValueError('缺少资源地址')
    if u.startswith('//'):
        u = 'https:' + u
    if not re.match(r'^https?://', u, re.I):
        u = 'https://' + u.lstrip('/')
    p = urlparse(u)
    if p.scheme.lower() not in ('http', 'https'):
        raise ValueError('只支持 http / https 地址')
    if not p.hostname:
        raise ValueError('地址缺少域名')
    if p.username or p.password:
        raise ValueError('地址里不允许带账号密码')
    ap = ALLOW_PRIVATE if allow_private is None else allow_private
    if not ap and _host_private(p.hostname):
        raise ValueError('已拦截内网 / 本机地址')
    return u


class _DiscoverRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        newurl = urljoin(req.full_url, newurl)
        _safe_remote_url(newurl)
        return super().redirect_request(req, fp, code, msg, headers, newurl)


def _open_remote(url, timeout=18, headers=None):
    url = _safe_remote_url(url)
    h = {'User-Agent': DISCOVER_UA, 'Accept': '*/*', 'Accept-Encoding': 'identity'}
    if headers:
        h.update(headers)
    req = urllib.request.Request(url, headers=h)
    ctx = ssl.create_default_context(cafile=_CA_BUNDLE or None)
    opener = urllib.request.build_opener(_DiscoverRedirect(), urllib.request.HTTPSHandler(context=ctx))
    return opener.open(req, timeout=timeout)


def _read_limited(resp, limit):
    chunks = []
    total = 0
    while True:
        b = resp.read(65536)
        if not b:
            break
        total += len(b)
        if total > limit:
            raise ValueError('内容超过 %d MB 上限' % (limit // 1048576))
        chunks.append(b)
    return b''.join(chunks)


def _fetch_remote(url, timeout=18, limit=DISCOVER_MAX_HTML, headers=None):
    with _open_remote(url, timeout=timeout, headers=headers) as r:
        final = r.geturl()
        _safe_remote_url(final)
        ctype = (r.headers.get('Content-Type') or '').split(';')[0].strip().lower()
        data = _read_limited(r, limit)
        return data, ctype, final, dict(r.headers)


def _fetch_json(url, timeout=18, limit=DISCOVER_MAX_HTML):
    data, ctype, final, headers = _fetch_remote(url, timeout=timeout, limit=limit)
    try:
        return json.loads(data.decode('utf-8', 'replace')), final, ctype
    except Exception as e:
        raise ValueError('返回的不是有效 JSON：%s' % e)


def _thumb_cache(url):
    key = hashlib.sha1(url.encode('utf-8')).hexdigest()
    p = os.path.join(DISCOVER_THUMB, key + '.png')
    try:
        if os.path.exists(p) and time.time() - os.path.getmtime(p) < 7 * 86400:
            return p
    except Exception:
        pass
    return p


def _make_thumb_bytes(url):
    os.makedirs(DISCOVER_THUMB, exist_ok=True)
    data, ctype, final, headers = _fetch_remote(url, timeout=15, limit=DISCOVER_MAX_THUMB,
                                                 headers={'Accept': 'image/*'})
    if not (ctype.startswith('image/') or ctype == 'application/octet-stream'):
        raise ValueError('预览不是图片')
    if ctype == 'image/svg+xml' or url.lower().split('?')[0].endswith('.svg'):
        raise ValueError('不预览 SVG')
    try:
        from PIL import Image, ImageOps
        with Image.open(io.BytesIO(data)) as im:
            im = ImageOps.exif_transpose(im)
            im.thumbnail((1400, 1400), Image.LANCZOS)
            if im.mode not in ('RGB', 'RGBA'):
                im = im.convert('RGBA' if 'A' in im.getbands() else 'RGB')
            buf = io.BytesIO()
            im.save(buf, 'PNG', optimize=True)
            return buf.getvalue()
    except Exception as e:
        raise ValueError('图片解不出来：%s' % str(e)[:80])


def _card(**kw):
    d = {'url': '', 'name': '', 'kind': '图片', 'source': '', 'license': '版权未知',
         'author': '', 'page': '', 'thumb': '', 'desc': ''}
    d.update(kw)
    return d


def _basename_from_url(url, fallback='资源'):
    try:
        path = urllib.parse.unquote(urlparse(url).path)
        nm = os.path.basename(path)
        if nm and len(nm) <= 160:
            return nm
    except Exception:
        pass
    return fallback


def _bing_search(q, limit=16):
    url = 'https://cn.bing.com/images/async?' + urlencode({
        'q': q, 'first': 1, 'count': max(12, min(35, limit * 2)), 'mmasync': 1, 'mkt': 'zh-CN'})
    data, ctype, final, headers = _fetch_remote(url, timeout=16, limit=5 * 1024 * 1024,
                                                headers={'Accept': 'text/html,*/*'})
    text = data.decode('utf-8', 'replace')
    out, seen = [], set()
    for m in re.finditer(r'm="([^"]+)"', text):
        raw = htmllib.unescape(m.group(1))
        try:
            o = json.loads(raw)
        except Exception:
            continue
        murl = (o.get('murl') or '').strip()
        turl = (o.get('turl') or '').strip()
        purl = (o.get('purl') or '').strip()
        if not (murl.startswith('http://') or murl.startswith('https://')):
            continue
        if murl in seen:
            continue
        seen.add(murl)
        title = (o.get('t') or '').strip() or _basename_from_url(murl, '图片')
        out.append(_card(url=murl, name=title[:120], kind='图片', source='Bing 图片',
                         license='版权未知（搜索引擎结果）', page=purl, thumb=turl,
                         desc='来自 Bing 图片搜索，原图直链可能受站点防盗链限制'))
        if len(out) >= limit:
            break
    return out


_ATOM = '{http://www.w3.org/2005/Atom}'


def _arxiv_search(q, limit=12):
    url = 'https://export.arxiv.org/api/query?' + urlencode({
        'search_query': 'all:' + q, 'start': 0, 'max_results': max(1, min(20, limit))})
    data, ctype, final, headers = _fetch_remote(url, timeout=20, limit=5 * 1024 * 1024)
    root = ET.fromstring(data)
    out = []
    for e in root.findall(_ATOM + 'entry'):
        title = (e.findtext(_ATOM + 'title') or '').strip().replace('\n', ' ')
        aid = (e.findtext(_ATOM + 'id') or '').strip()
        authors = []
        for a in e.findall(_ATOM + 'author'):
            nm = (a.findtext(_ATOM + 'name') or '').strip()
            if nm:
                authors.append(nm)
        pdf = ''
        for ln in e.findall(_ATOM + 'link'):
            if (ln.get('type') or '').lower() == 'application/pdf' or (ln.get('title') or '').lower() == 'pdf':
                pdf = ln.get('href') or ''
                break
        if not pdf:
            continue
        nm = re.sub(r'[\\/:*?"<>|]', '_', title)[:100].strip() or '论文'
        out.append(_card(url=pdf, name=nm + '.pdf', kind='文档', source='arXiv',
                         license='arXiv（按论文许可）', author='、'.join(authors[:3]),
                         page=aid, desc=(e.findtext(_ATOM + 'summary') or '').strip().replace('\n', ' ')[:220]))
        if len(out) >= limit:
            break
    return out


def _openalex_search(q, limit=12):
    url = 'https://api.openalex.org/works?' + urlencode({
        'search': q, 'per-page': max(1, min(20, limit)), 'filter': 'is_oa:true'})
    data, final, ctype = _fetch_json(url, timeout=20, limit=5 * 1024 * 1024)
    out = []
    for w in (data.get('results') or []):
        title = (w.get('display_name') or '').strip()
        best = w.get('best_oa_location') or {}
        pdf = (best.get('pdf_url') or '').strip()
        if not pdf:
            continue
        page = (best.get('landing_page_url') or (w.get('primary_location') or {}).get('landing_page_url')
                or (w.get('open_access') or {}).get('oa_url') or '')
        authors = []
        for a in (w.get('authorships') or [])[:3]:
            nm = ((a.get('author') or {}).get('display_name') or '').strip()
            if nm:
                authors.append(nm)
        lic = (best.get('license') or (w.get('open_access') or {}).get('oa_status') or '开放获取')
        nm = re.sub(r'[\\/:*?"<>|]', '_', title)[:100].strip() or '论文'
        out.append(_card(url=pdf, name=nm + '.pdf', kind='文档', source='OpenAlex',
                         license=lic, author='、'.join(authors), page=page,
                         desc='开放获取论文，PDF 由 OpenAlex 指向'))
        if len(out) >= limit:
            break
    return out


def _search_one_source(key, q, limit):
    if key == 'bing':
        return _bing_search(q, limit)
    if key == 'arxiv':
        return _arxiv_search(q, limit)
    if key == 'openalex':
        return _openalex_search(q, limit)
    return []


def discover_sources():
    return {'sources': DISCOVER_SOURCES, 'kinds': [{'key': k, 'name': v} for k, v in DISCOVER_KIND.items()],
            'note': 'Google 在当前网络不可达，未作为默认源；Bing 图片可选，版权需自行确认。'}


def discover_search(q, kinds='', sources='', limit=16):
    q = (q or '').strip()
    if not q:
        return {'ok': False, 'msg': '请输入关键词', 'items': [], 'status': []}
    if len(q) > 80:
        q = q[:80]
    kind_names = set()
    for k in (kinds or '').split(','):
        k = k.strip()
        if k in DISCOVER_KIND:
            kind_names.add(DISCOVER_KIND[k])
        elif k in DISCOVER_KIND.values():
            kind_names.add(k)
    if not kind_names:
        kind_names = set(DISCOVER_KIND.values())
    want = [s.strip() for s in (sources or '').split(',') if s.strip()]
    if not want:
        want = [x['key'] for x in DISCOVER_SOURCES]
    try:
        limit = max(4, min(32, int(limit or 16)))
    except Exception:
        limit = 16

    def run(src):
        t0 = time.time()
        if not set(src['kinds']) & kind_names:
            return src['name'], [], '跳过（与所选类型不匹配）', 0
        try:
            rows = _search_one_source(src['key'], q, limit)
            return src['name'], rows, '', time.time() - t0
        except Exception as e:
            return src['name'], [], str(e)[:160], time.time() - t0

    selected = [s for s in DISCOVER_SOURCES if s['key'] in want]
    status, rows = [], []
    from concurrent.futures import ThreadPoolExecutor
    with ThreadPoolExecutor(max_workers=max(1, min(3, len(selected)))) as ex:
        futs = [ex.submit(run, s) for s in selected]
        for f in futs:
            nm, rs, err, sec = f.result()
            status.append({'source': nm, 'count': len(rs), 'error': err, 'seconds': round(sec, 1)})
            rows.extend(rs)
    seen, uniq = set(), []
    for r in rows:
        key = (r.get('url') or '').strip()
        if not key or key in seen:
            continue
        seen.add(key)
        uniq.append(r)
    uniq = uniq[:96]
    return {'ok': True, 'items': uniq, 'status': status, 'q': q, 'total': len(uniq),
            'note': '只搜公开可访问资源；下载先入隔离区，校验和扫描通过后再入库。'}


class _SiteHTML(HTMLParser):
    """只解析公开网页里的媒体地址和同域链接，不执行脚本、不加载页面资源。"""

    def __init__(self, page_url):
        super().__init__(convert_charrefs=True)
        self.page_url = page_url
        self.title = ''
        self._in_title = False
        self.media = []
        self.links = []

    def handle_starttag(self, tag, attrs):
        a = {k.lower(): (v or '') for k, v in attrs}
        if tag == 'title':
            self._in_title = True
        if tag == 'meta':
            prop = (a.get('property') or a.get('name') or '').lower()
            content = (a.get('content') or '').strip()
            km = {'og:image': '图片', 'og:video': '视频', 'og:audio': '音频', 'twitter:image': '图片'}
            if prop in km and content:
                self.media.append({'url': urljoin(self.page_url, content), 'name': '', 'kind': km[prop]})
        if tag in ('img', 'video', 'audio', 'source'):
            src = (a.get('src') or a.get('data-src') or a.get('data-original') or '').strip()
            if src and not src.startswith(('data:', 'javascript:', 'blob:')):
                kind = '视频' if tag in ('video', 'source') else ('音频' if tag == 'audio' else '图片')
                self.media.append({'url': urljoin(self.page_url, src),
                                   'name': (a.get('alt') or a.get('title') or '').strip(), 'kind': kind})
            srcset = (a.get('srcset') or a.get('data-srcset') or '').strip()
            if srcset:
                first = srcset.split(',')[0].strip().split(' ')[0]
                if first and not first.startswith(('data:', 'javascript:', 'blob:')):
                    self.media.append({'url': urljoin(self.page_url, first),
                                       'name': (a.get('alt') or a.get('title') or '').strip(), 'kind': '图片'})
        if tag == 'a':
            href = (a.get('href') or '').strip()
            if href and not href.startswith(('javascript:', '#', 'mailto:', 'tel:')):
                self.links.append(urljoin(self.page_url, href))

    def handle_endtag(self, tag):
        if tag == 'title':
            self._in_title = False

    def handle_data(self, data):
        if self._in_title and data.strip():
            self.title = (self.title + ' ' + data.strip()).strip()[:200]


def _kind_from_url(url):
    ext = os.path.splitext(urlparse(url).path)[1].lower()
    if ext in DISCOVER_DL_IMAGE:
        return '图片'
    if ext in DISCOVER_DL_VIDEO:
        return '视频'
    if ext in DISCOVER_DL_AUDIO:
        return '音频'
    if ext in DISCOVER_DL_DOC:
        return '文档'
    return ''


def _site_robots_allowed(base, page_url):
    try:
        robots = base.rstrip('/') + '/robots.txt'
        data, ctype, final, headers = _fetch_remote(robots, timeout=8, limit=512 * 1024,
                                                    headers={'Accept': 'text/plain,*/*'})
        text = data.decode('utf-8', 'replace')
        rp = urllib.robotparser.RobotFileParser()
        rp.parse(text.splitlines())
        return rp.can_fetch(DISCOVER_UA, page_url), ''
    except Exception as e:
        # robots 取不到时按“允许但限速”处理；真正禁止抓取的站点通常会在页面上挑战或返回 403
        return True, 'robots.txt 读取失败，按限速抓取：%s' % str(e)[:60]


def discover_site(url, q='', kinds='', max_pages=5, max_items=80, allow_private=None):
    u = (url or '').strip()
    if not u:
        return {'ok': False, 'msg': '请输入站点地址', 'items': [], 'pages': 0}
    try:
        u = _safe_remote_url(u, allow_private=allow_private)
    except Exception as e:
        return {'ok': False, 'msg': str(e), 'items': [], 'pages': 0}
    q = (q or '').strip()[:80]
    kind_names = set()
    for k in (kinds or '').split(','):
        if k in DISCOVER_KIND:
            kind_names.add(DISCOVER_KIND[k])
        elif k in DISCOVER_KIND.values():
            kind_names.add(k)
    if not kind_names:
        kind_names = set(DISCOVER_KIND.values())
    try:
        max_pages = max(1, min(10, int(max_pages or 5)))
        max_items = max(5, min(150, int(max_items or 80)))
    except Exception:
        max_pages, max_items = 5, 80

    # 用户直接贴了一张图片/视频/PDF 直链：不再抓页面，直接作为单条结果
    direct_kind = _kind_from_url(u)
    if direct_kind:
        return {'ok': True, 'items': [_card(url=u, name=_basename_from_url(u, direct_kind),
                                            kind=direct_kind, source='站点嗅探',
                                            license='未知（需确认授权）', page=u,
                                            thumb=u if direct_kind == '图片' else '')],
                'pages': 0, 'title': '', 'note': '这是一个资源直链，可直接下载并校验。'}

    host = urlparse(u).hostname
    base = '%s://%s' % (urlparse(u).scheme, urlparse(u).netloc)
    allowed, rwarn = _site_robots_allowed(base, u)
    if not allowed:
        return {'ok': False, 'msg': '该站点 robots.txt 禁止抓取这个页面', 'items': [], 'pages': 0,
                'warnings': [rwarn] if rwarn else []}

    seen_pages, seen_media, items, warnings = set(), set(), [], []
    queue = [(u, 0)]
    pages = 0
    while queue and pages < max_pages and len(items) < max_items:
        page_url, depth = queue.pop(0)
        pkey = page_url.split('#')[0]
        if pkey in seen_pages:
            continue
        seen_pages.add(pkey)
        try:
            data, ctype, final, headers = _fetch_remote(
                page_url, timeout=16, limit=DISCOVER_MAX_HTML, headers={'Accept': 'text/html,*/*'})
            if ctype and not (ctype.startswith('text/html') or ctype.startswith('application/xhtml')):
                if _kind_from_url(final):
                    items.append(_card(url=final, name=_basename_from_url(final, '资源'),
                                       kind=_kind_from_url(final), source='站点嗅探',
                                       license='未知（需确认授权）', page=final,
                                       thumb=final if _kind_from_url(final) == '图片' else ''))
                break
            parser = _SiteHTML(final)
            parser.feed(data.decode('utf-8', 'replace'))
            pages += 1
            page_title = parser.title or (urlparse(final).hostname or '')
            media = list(parser.media)
            for link in parser.links:
                lk = link.split('#')[0]
                if _kind_from_url(lk) in DISCOVER_KIND.values():
                    media.append({'url': lk, 'name': '', 'kind': _kind_from_url(lk)})
            for m in media:
                mu = (m.get('url') or '').split('#')[0]
                if not mu or mu in seen_media:
                    continue
                mk = m.get('kind') or _kind_from_url(mu)
                if mk not in kind_names:
                    continue
                nm = (m.get('name') or '').strip() or _basename_from_url(mu, mk)
                if q and q.lower() not in (mu + ' ' + nm + ' ' + page_title).lower():
                    continue
                seen_media.add(mu)
                items.append(_card(url=mu, name=nm[:120], kind=mk, source='站点嗅探',
                                   license='未知（个人站点，使用前需作者授权）', page=final,
                                   thumb=mu if mk == '图片' else '', desc=page_title[:180]))
                if len(items) >= max_items:
                    break
            # 只跟同域、看起来像页面的链接；媒体链接已经在上面收集
            if depth < 2 and pages < max_pages:
                for link in parser.links:
                    lk = link.split('#')[0]
                    if not lk.startswith(('http://', 'https://')):
                        continue
                    lp = urlparse(lk)
                    if lp.hostname != host or _kind_from_url(lk):
                        continue
                    ext = os.path.splitext(lp.path)[1].lower()
                    if ext and ext not in ('.html', '.htm', '.shtml', '.php', '.asp', '.aspx'):
                        continue
                    if lk not in seen_pages and (lk, depth + 1) not in queue:
                        if len(queue) < max_pages * 3:
                            queue.append((lk, depth + 1))
            if queue:
                time.sleep(0.35)
        except Exception as e:
            warnings.append('%s：%s' % (page_url[:80], str(e)[:100]))
            continue

    if not items:
        msg = ('该站点前 %d 页没有找到可下载的公开资源' % pages)
        if q:
            msg += '，已按关键词「%s」过滤；可试试不带关键词' % q
        return {'ok': True, 'items': [], 'pages': pages, 'title': '', 'msg': msg,
                'warnings': warnings[:8], 'note': '站点嗅探只读公开页面，不绕过登录/验证码/防盗链。'}
    return {'ok': True, 'items': items, 'pages': pages, 'title': '', 'warnings': warnings[:8],
            'note': '只提取页面里公开的媒体直链；个人站点资源默认有版权，使用前请确认授权。'}


# ---------- v1.8 自建资源索引 ----------
# 设计目标：不依赖搜索引擎 API，把用户指定的公开站点抓成自己的本地索引。
# 只存标题/媒体 URL/来源页/时间，不复制文件；抓取遵守 robots.txt，同域限速。

def _index_conn():
    os.makedirs(IDX, exist_ok=True)
    con = sqlite3.connect(INDEX_DB, timeout=30)
    con.row_factory = sqlite3.Row
    con.executescript("""
    CREATE TABLE IF NOT EXISTS sources(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      url TEXT UNIQUE NOT NULL,
      name TEXT DEFAULT '',
      enabled INTEGER DEFAULT 1,
      added_at INTEGER DEFAULT 0,
      last_crawl INTEGER DEFAULT 0,
      last_status TEXT DEFAULT '',
      last_error TEXT DEFAULT '',
      page_count INTEGER DEFAULT 0,
      item_count INTEGER DEFAULT 0
    );
    CREATE TABLE IF NOT EXISTS pages(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      source_id INTEGER NOT NULL,
      url TEXT NOT NULL,
      title TEXT DEFAULT '',
      fetched_at INTEGER DEFAULT 0,
      run_id INTEGER DEFAULT 0,
      UNIQUE(source_id, url)
    );
    CREATE TABLE IF NOT EXISTS items(
      id INTEGER PRIMARY KEY AUTOINCREMENT,
      source_id INTEGER NOT NULL,
      page_url TEXT DEFAULT '',
      url TEXT NOT NULL,
      name TEXT DEFAULT '',
      kind TEXT DEFAULT '',
      license TEXT DEFAULT '',
      author TEXT DEFAULT '',
      thumb TEXT DEFAULT '',
      desc TEXT DEFAULT '',
      search_text TEXT DEFAULT '',
      found_at INTEGER DEFAULT 0,
      run_id INTEGER DEFAULT 0,
      UNIQUE(source_id, url)
    );
    CREATE INDEX IF NOT EXISTS idx_isource ON items(source_id);
    CREATE INDEX IF NOT EXISTS idx_ikind ON items(kind);
    CREATE INDEX IF NOT EXISTS idx_ipage ON pages(source_id);
    """)
    return con


def _index_job(**kw):
    with INDEX_LOCK:
        INDEX_JOB.update(kw)


def index_status():
    with INDEX_LOCK:
        return dict(INDEX_JOB)


def _index_norm_source(url):
    u = (url or '').strip()
    if not u:
        raise ValueError('请输入站点地址')
    if not re.match(r'^https?://', u, re.I):
        u = 'https://' + u.lstrip('/')
    u = u.split('#')[0]
    u = _safe_remote_url(u)
    p = urlparse(u)
    if not p.hostname:
        raise ValueError('地址缺少域名')
    base = '%s://%s' % (p.scheme.lower(), p.netloc.lower())
    return u, base, p.hostname.lower()


def index_sources():
    con = _index_conn()
    rows = con.execute('SELECT id,url,name,enabled,added_at,last_crawl,last_status,last_error,'
                       'page_count,item_count FROM sources ORDER BY id DESC').fetchall()
    con.close()
    return {'ok': True, 'sources': [dict(r) for r in rows],
            'total_items': sum(int(r['item_count'] or 0) for r in rows)}


def index_add_source(url, name=''):
    try:
        u, base, host = _index_norm_source(url)
    except Exception as e:
        return {'ok': False, 'msg': str(e)}
    con = _index_conn()
    if con.execute('SELECT id FROM sources WHERE url=?', (u,)).fetchone():
        con.close()
        return {'ok': False, 'msg': '这个源已经在索引里了'}
    nm = (name or '').strip()[:80] or host
    con.execute('INSERT INTO sources(url,name,added_at,last_status) VALUES(?,?,?,?)',
                (u, nm, int(time.time()), '未抓取'))
    con.commit()
    sid = con.execute('SELECT id FROM sources WHERE url=?', (u,)).fetchone()[0]
    con.close()
    return {'ok': True, 'id': sid, 'name': nm, 'url': u, 'msg': '已添加，点「更新索引」开始抓取'}


def index_remove_source(source_id):
    try:
        sid = int(source_id or 0)
    except Exception:
        sid = 0
    if not sid:
        return {'ok': False, 'msg': '缺少源编号'}
    con = _index_conn()
    con.execute('DELETE FROM items WHERE source_id=?', (sid,))
    con.execute('DELETE FROM pages WHERE source_id=?', (sid,))
    con.execute('DELETE FROM sources WHERE id=?', (sid,))
    con.commit()
    con.close()
    return {'ok': True}


def _index_robots(base):
    """一次抓取只读一次 robots.txt；读不到就按允许但限速处理。"""
    try:
        data, ctype, final, headers = _fetch_remote(
            base.rstrip('/') + '/robots.txt', timeout=8, limit=512 * 1024,
            headers={'Accept': 'text/plain,*/*'})
        rp = urllib.robotparser.RobotFileParser()
        rp.parse(data.decode('utf-8', 'replace').splitlines())
        return rp
    except Exception:
        return None


def _index_crawl_source(con, source, run_id, source_index, total_sources):
    sid = int(source['id'])
    seed = source['url']
    base = '%s://%s' % (urlparse(seed).scheme.lower(), urlparse(seed).netloc.lower())
    host = (urlparse(seed).hostname or '').lower()
    rp = _index_robots(base)
    pages = items = 0
    warnings = []
    seen_pages, seen_media = set(), set()
    queue = [(seed, 0)]
    title = ''

    def add_item(mu, name, kind, page_url, page_title, thumb=''):
        nonlocal items
        mu = (mu or '').split('#')[0]
        if not mu or mu in seen_media:
            return
        k = kind or _kind_from_url(mu)
        if k not in DISCOVER_KIND.values():
            return
        try:
            mu = _safe_remote_url(mu)
        except Exception:
            return
        seen_media.add(mu)
        nm = (name or '').strip() or _basename_from_url(mu, k)
        nm = re.sub(r'[\\/:*?"<>|\r\n\t]', '_', nm)[:110]
        desc = (page_title or '')[:180]
        search_text = ('%s %s %s %s %s' % (nm, desc, page_url, mu, k)).lower()
        con.execute(
            'INSERT OR REPLACE INTO items(source_id,page_url,url,name,kind,license,author,thumb,desc,'
            'search_text,found_at,run_id) VALUES(?,?,?,?,?,?,?,?,?,?,?,?)',
            (sid, page_url, mu, nm, k, '未标注（需确认授权）', '', thumb,
             desc, search_text, int(time.time()), run_id))
        items += 1

    # 直接贴媒体直链：只收这一条，不再抓页面
    direct = _kind_from_url(seed)
    if direct:
        add_item(seed, _basename_from_url(seed, direct), direct, seed, '', seed if direct == '图片' else '')
        con.execute('INSERT OR REPLACE INTO pages(source_id,url,title,fetched_at,run_id) '
                    'VALUES(?,?,?,?,?)', (sid, seed, '', int(time.time()), run_id))
        pages = 1
    else:
        while queue and pages < INDEX_MAX_PAGES and items < INDEX_MAX_ITEMS:
            page_url, depth = queue.pop(0)
            pkey = page_url.split('#')[0]
            if pkey in seen_pages:
                continue
            seen_pages.add(pkey)
            if rp is not None and not rp.can_fetch(DISCOVER_UA, page_url):
                warnings.append('robots 禁止：' + page_url[:90])
                continue
            try:
                data, ctype, final, headers = _fetch_remote(
                    page_url, timeout=16, limit=DISCOVER_MAX_HTML,
                    headers={'Accept': 'text/html,*/*'})
                if ctype and not (ctype.startswith('text/html') or ctype.startswith('application/xhtml')):
                    k = _kind_from_url(final)
                    if k:
                        add_item(final, _basename_from_url(final, k), k, final, '',
                                 final if k == '图片' else '')
                        pages += 1
                    break
                parser = _SiteHTML(final)
                parser.feed(data.decode('utf-8', 'replace'))
                pages += 1
                page_title = parser.title or (urlparse(final).hostname or '')
                if not title:
                    title = page_title
                con.execute('INSERT OR REPLACE INTO pages(source_id,url,title,fetched_at,run_id) '
                            'VALUES(?,?,?,?,?)',
                            (sid, final, page_title[:200], int(time.time()), run_id))
                media = list(parser.media)
                for link in parser.links:
                    lk = link.split('#')[0]
                    lk_kind = _kind_from_url(lk)
                    if lk_kind:
                        media.append({'url': lk, 'name': '', 'kind': lk_kind})
                for m in media:
                    mu = (m.get('url') or '').split('#')[0]
                    mk = m.get('kind') or _kind_from_url(mu)
                    add_item(mu, (m.get('name') or '').strip(), mk, final, page_title,
                             mu if mk == '图片' else '')
                    if items >= INDEX_MAX_ITEMS:
                        break
                if depth < 2 and pages < INDEX_MAX_PAGES:
                    for link in parser.links:
                        lk = link.split('#')[0]
                        if not lk.startswith(('http://', 'https://')):
                            continue
                        lp = urlparse(lk)
                        if lp.hostname != host or _kind_from_url(lk):
                            continue
                        ext = os.path.splitext(lp.path)[1].lower()
                        if ext and ext not in ('.html', '.htm', '.shtml', '.php', '.asp', '.aspx'):
                            continue
                        if lk not in seen_pages and len(queue) < INDEX_MAX_PAGES * 4:
                            queue.append((lk, depth + 1))
                _index_job(pages=pages, items=items,
                           msg='正在抓取 %s（%d 页 / %d 条）' % (host, pages, items))
                if queue:
                    time.sleep(0.35)
            except Exception as e:
                warnings.append('%s：%s' % (page_url[:80], str(e)[:100]))
                continue

    con.execute('DELETE FROM items WHERE source_id=? AND run_id<>?', (sid, run_id))
    con.execute('DELETE FROM pages WHERE source_id=? AND run_id<>?', (sid, run_id))
    con.commit()
    pcount = con.execute('SELECT COUNT(*) FROM pages WHERE source_id=?', (sid,)).fetchone()[0]
    icount = con.execute('SELECT COUNT(*) FROM items WHERE source_id=?', (sid,)).fetchone()[0]
    status = 'ok' if (pages or items) else 'empty'
    note = ('已抓 %d 页，索引 %d 条' % (pages, items)) if pages or items else '没有抓到公开媒体资源'
    if warnings:
        note += '；' + warnings[0]
    con.execute('UPDATE sources SET last_crawl=?,last_status=?,last_error=?,page_count=?,item_count=? '
                'WHERE id=?', (int(time.time()), status, note[:300], pcount, icount, sid))
    con.commit()
    return {'pages': pages, 'items': items, 'title': title, 'note': note, 'warnings': warnings[:5]}


def _index_crawl_worker(source_id=0):
    con = None
    try:
        con = _index_conn()
        if source_id:
            rows = con.execute('SELECT * FROM sources WHERE id=?', (int(source_id),)).fetchall()
        else:
            rows = con.execute('SELECT * FROM sources WHERE enabled=1 ORDER BY id').fetchall()
        if not rows:
            _index_job(running=False, phase='ready', progress=100, msg='还没有索引源，先添加站点',
                       error='', source='')
            return
        total = len(rows)
        for i, src in enumerate(rows):
            sid = int(src['id'])
            name = src['name'] or src['url']
            _index_job(source=name, pages=0, items=0,
                       msg='正在抓取 %s（%d/%d）' % (name, i + 1, total),
                       progress=min(94, 4 + int(90 * i / total)))
            con.execute('UPDATE sources SET last_status=?,last_error=? WHERE id=?',
                        ('抓取中', '', sid))
            con.commit()
            run_id = int(time.time() * 1000)
            try:
                r = _index_crawl_source(con, src, run_id, i, total)
                _index_job(pages=r['pages'], items=r['items'],
                           msg='%s：%s' % (name, r['note']),
                           progress=min(96, 4 + int(90 * (i + 1) / total)))
            except Exception as e:
                con.rollback()
                con.execute('UPDATE sources SET last_status=?,last_error=? WHERE id=?',
                            ('error', str(e)[:240], sid))
                con.commit()
                _index_job(error=str(e)[:240])
        _index_job(running=False, phase='ready', progress=100,
                   msg='索引更新完成', source='')
    except Exception as e:
        _index_job(running=False, phase='error', progress=100,
                   msg='索引更新失败：%s' % str(e)[:200], error=str(e)[:240])
    finally:
        try:
            if con:
                con.close()
        except Exception:
            pass


def start_index_crawl(source_id=0):
    with INDEX_LOCK:
        if INDEX_JOB.get('running'):
            return False, '正在更新索引，请等这次结束'
        INDEX_JOB.update(running=True, phase='crawl', msg='准备抓取…', progress=2,
                         source='', pages=0, items=0, error='', started=time.time())
    t = threading.Thread(target=_index_crawl_worker, args=(source_id,), daemon=True)
    t.start()
    return True, '已开始更新索引'


def index_search(q, kinds='', sources='', limit=120):
    q = (q or '').strip()[:80]
    kind_names = set()
    for k in (kinds or '').split(','):
        k = k.strip()
        if k in DISCOVER_KIND:
            kind_names.add(DISCOVER_KIND[k])
        elif k in DISCOVER_KIND.values():
            kind_names.add(k)
    if not kind_names:
        kind_names = set(DISCOVER_KIND.values())
    try:
        limit = max(1, min(300, int(limit or 120)))
    except Exception:
        limit = 120
    where = ["i.kind IN (%s)" % ','.join('?' for _ in kind_names)]
    args = list(kind_names)
    for token in (q.split() if q else []):
        where.append('i.search_text LIKE ?')
        args.append('%' + token.lower() + '%')
    ids = []
    for s in (sources or '').split(','):
        if s.strip().isdigit():
            ids.append(int(s.strip()))
    if ids:
        where.append('i.source_id IN (%s)' % ','.join('?' for _ in ids))
        args.extend(ids)
    con = _index_conn()
    sql = ('SELECT i.id,i.source_id,i.page_url,i.url,i.name,i.kind,i.license,i.author,i.thumb,i.desc,'
           'i.found_at,s.name AS source_name FROM items i JOIN sources s ON s.id=i.source_id '
           'WHERE ' + ' AND '.join(where) + ' ORDER BY i.found_at DESC LIMIT ?')
    args.append(limit)
    try:
        rows = con.execute(sql, args).fetchall()
    except Exception as e:
        con.close()
        return {'ok': False, 'msg': '索引查询失败：' + str(e)[:160], 'items': [], 'status': []}
    con.close()
    items = []
    for r in rows:
        items.append(_card(url=r['url'], name=r['name'], kind=r['kind'],
                           source=r['source_name'] or '自建索引', license=r['license'] or '未标注',
                           author=r['author'] or '', page=r['page_url'] or '',
                           thumb=r['thumb'] or (r['url'] if r['kind'] == '图片' else ''),
                           desc=r['desc'] or ''))
    return {'ok': True, 'items': items, 'status': [], 'q': q, 'total': len(items),
            'note': '来自你添加的站点索引；点卡片可预览，下载仍走隔离区校验。'}


# ---------- 受控下载：隔离区 + 魔数校验 + Defender ----------

def _discover_name(name, ctype, url, kind):
    nm = (name or '').strip()
    nm = re.sub(r'[\\/:*?"<>|\r\n\t]', '_', nm).strip(' .')
    if not nm:
        nm = _basename_from_url(url, DISCOVER_KIND.get(kind, '资源'))
        nm = re.sub(r'[\\/:*?"<>|\r\n\t]', '_', nm)
    if len(nm) > 110:
        stem, ext = os.path.splitext(nm)
        nm = stem[:100] + ext[:10]
    ext = os.path.splitext(nm)[1].lower()
    if ext not in DISCOVER_SAFE_EXT:
        ext = _discover_ext(ctype, url)
        if ext:
            nm = os.path.splitext(nm)[0] + ext
    return nm


def _discover_ext(ctype, url):
    ctype = (ctype or '').lower()
    if ctype in DISCOVER_CTYPE_EXT:
        return DISCOVER_CTYPE_EXT[ctype]
    ext = os.path.splitext(urlparse(url).path)[1].lower()
    if ext in DISCOVER_SAFE_EXT:
        return ext
    return ''


def _discover_magic_ok(ext, head):
    ext = ext.lower()
    h = head or b''
    if ext in DISCOVER_DL_IMAGE:
        if ext in ('.jpg', '.jpeg'):
            return h.startswith(b'\xff\xd8\xff')
        if ext == '.png':
            return h.startswith(b'\x89PNG\r\n\x1a\n')
        if ext == '.gif':
            return h.startswith((b'GIF87a', b'GIF89a'))
        if ext == '.webp':
            return h[:4] == b'RIFF' and h[8:12] == b'WEBP'
        if ext == '.bmp':
            return h.startswith(b'BM')
        if ext in ('.tif', '.tiff'):
            return h.startswith((b'II*\x00', b'MM\x00*'))
        if ext == '.avif':
            return b'ftyp' in h[:32] and (b'avif' in h[:64] or b'avis' in h[:64])
        return False
    if ext == '.pdf':
        return h.startswith(b'%PDF-')
    if ext in ('.ppt', '.doc'):
        return h.startswith(b'\xd0\xcf\x11\xe0\xa1\xb1\x1a\xe1')
    if ext in ('.pptx', '.docx', '.xlsx'):
        return h.startswith(b'PK\x03\x04')
    if ext in DISCOVER_DL_VIDEO:
        if ext in ('.mp4', '.m4v', '.mov'):
            return b'ftyp' in h[:32]
        if ext in ('.webm', '.mkv'):
            return h.startswith(b'\x1aE\xdf\xa3')
        if ext == '.avi':
            return h[:4] == b'RIFF' and b'AVI' in h[8:16]
        if ext == '.flv':
            return h.startswith(b'FLV')
        return False
    if ext in DISCOVER_DL_AUDIO:
        if ext == '.mp3':
            return h.startswith(b'ID3') or h[:2] in (b'\xff\xfb', b'\xff\xf3', b'\xff\xf2')
        if ext == '.wav':
            return h[:4] == b'RIFF' and h[8:12] == b'WAVE'
        if ext == '.ogg' or ext == '.opus':
            return h.startswith(b'OggS')
        if ext == '.flac':
            return h.startswith(b'fLaC')
        if ext == '.m4a' or ext == '.aac':
            return b'ftyp' in h[:32] or h[:2] in (b'\xff\xf1', b'\xff\xf9')
        return False
    return False


def _defender_scan(path):
    """调用 Windows Defender 命令行扫描；没装/找不到就返回 unavailable，不假装安全。"""
    exes = []
    try:
        exes += glob.glob(os.path.join(os.environ.get('ProgramData', r'C:\ProgramData'),
                                       'Microsoft', 'Windows Defender', 'Platform', '*', 'MpCmdRun.exe'))
    except Exception:
        pass
    for p in (r'C:\Program Files\Windows Defender\MpCmdRun.exe',
              r'C:\Program Files (x86)\Windows Defender\MpCmdRun.exe'):
        if os.path.exists(p):
            exes.append(p)
    if not exes:
        return 'unavailable', '未找到 Windows Defender 命令行'
    exe = max(exes, key=lambda p: os.path.getmtime(p))
    try:
        p = subprocess.run([exe, '-Scan', '-ScanType', '3', '-File', path, '-DisableRemediation'],
                           capture_output=True, text=True, timeout=120, creationflags=0x08000000)
        out = ((p.stdout or '') + (p.stderr or '')).strip()
        low = out.lower()
        if p.returncode == 0:
            return 'clean', out[-200:]
        if 'product/feature disabled' in low or 'feature disabled' in low:
            return 'unavailable', 'Windows Defender 功能未启用'
        if p.returncode == 2 and ('threat' in low or 'found' in low or 'detected' in low
                                  or '检测到' in out or '威胁' in out):
            return 'threat', out[-300:]
        return 'error', ('Defender 返回码 %s：%s' % (p.returncode, out[-200:]))
    except subprocess.TimeoutExpired:
        return 'error', 'Defender 扫描超时'
    except Exception as e:
        return 'error', str(e)[:160]


def _discover_download_worker(token, meta):
    qdir = os.path.join(DISCOVER_QUAR, token)
    os.makedirs(qdir, exist_ok=True)
    part = os.path.join(qdir, 'download.part')
    try:
        _discover_job(phase='connecting', msg='正在连接资源地址…', progress=3)
        url = _safe_remote_url(meta.get('url'))
        with _open_remote(url, timeout=25, headers={'Accept': '*/*'}) as r:
            final = r.geturl()
            _safe_remote_url(final)
            ctype = (r.headers.get('Content-Type') or '').split(';')[0].strip().lower()
            length = r.headers.get('Content-Length')
            if ctype.startswith(('text/', 'application/json', 'application/javascript', 'image/svg')):
                raise ValueError('目标返回的是网页/脚本，不是资源本体：%s' % ctype)
            size = 0
            with open(part, 'wb') as f:
                while True:
                    b = r.read(65536)
                    if not b:
                        break
                    size += len(b)
                    if size > DISCOVER_MAX_DL:
                        raise ValueError('文件超过 %d MB 上限' % (DISCOVER_MAX_DL // 1048576))
                    f.write(b)
                    if length:
                        try:
                            pct = min(92, 3 + int(size / max(1, int(length)) * 86))
                            _discover_job(progress=pct, msg='正在下载 %s / %s' % (
                                _human_size(size), _human_size(int(length))))
                        except Exception:
                            pass
                    elif size // 1048576:
                        _discover_job(progress=min(92, 3 + size // (2 * 1048576)),
                                      msg='正在下载 %s' % _human_size(size))
        if not os.path.exists(part) or os.path.getsize(part) == 0:
            raise ValueError('下载为空文件')
        head = open(part, 'rb').read(64)
        ext = _discover_ext(ctype, final or url)
        if not ext:
            raise ValueError('无法判断文件类型（Content-Type：%s）' % (ctype or '未知'))
        if not _discover_magic_ok(ext, head):
            raise ValueError('文件头与扩展名 %s 不符，已拒绝' % ext)
        name = _discover_name(meta.get('name'), ctype, final or url, meta.get('kind'))
        if os.path.splitext(name)[1].lower() != ext:
            name = os.path.splitext(name)[0] + ext
        size = os.path.getsize(part)
        sha = hashlib.sha256(open(part, 'rb').read()).hexdigest() if size < 64 * 1024 * 1024 else ''
        final_path = os.path.join(qdir, name)
        if os.path.exists(final_path):
            final_path = _unique_target(qdir, name)
        os.replace(part, final_path)
        _discover_job(phase='scanning', progress=94, msg='文件已写入隔离区，正在用 Defender 扫描…')
        scan, scan_msg = _defender_scan(final_path)
        if scan == 'threat':
            try:
                os.remove(final_path)
                os.rmdir(qdir)
            except Exception:
                pass
            raise ValueError('Defender 检出威胁，已删除隔离文件：%s' % scan_msg)
        media = media_of(os.path.splitext(final_path)[1]) or DISCOVER_KIND.get(meta.get('kind'), '文档')
        result = {'token': token, 'path': final_path, 'name': os.path.basename(final_path),
                  'size': size, 'ctype': ctype, 'sha256': sha, 'scan': scan,
                  'scan_msg': scan_msg[:180], 'media': media,
                  'source': meta.get('source') or '', 'license': meta.get('license') or '',
                  'page': meta.get('page') or '', 'title': meta.get('title') or meta.get('name') or '',
                  'url': final}
        _discover_job(phase='ready', progress=100, running=False,
                      msg='下载完成，已通过文件头校验' + ('，Defender 未检出威胁' if scan == 'clean' else '，但未执行 Defender 扫描'),
                      result=result)
    except Exception as e:
        try:
            if os.path.exists(part):
                os.remove(part)
            if os.path.isdir(qdir) and not os.listdir(qdir):
                os.rmdir(qdir)
        except Exception:
            pass
        _discover_job(phase='error', progress=100, running=False, error=str(e)[:240],
                      msg='下载失败：' + str(e)[:200])


def _human_size(n):
    try:
        n = float(n)
    except Exception:
        return ''
    if n >= 1048576:
        return '%.1f MB' % (n / 1048576)
    return '%.0f KB' % (n / 1024)


def start_discover_download(meta):
    with DISCOVER_LOCK:
        if DISCOVER_JOB.get('running'):
            return False, '已有下载任务在跑，请等它结束'
        token = uuid.uuid4().hex[:16]
        DISCOVER_JOB.update({'running': True, 'phase': 'starting', 'msg': '准备下载…',
                             'progress': 0, 'result': None, 'error': '', 'started': time.time()})
    t = threading.Thread(target=_discover_download_worker, args=(token, dict(meta)), daemon=True)
    t.start()
    return True, token


def discover_ingest(token):
    token = (token or '').strip()
    if not re.match(r'^[0-9a-f]{16}$', token):
        return {'ok': False, 'msg': '下载凭据无效'}
    qdir = os.path.realpath(os.path.join(DISCOVER_QUAR, token))
    root = os.path.realpath(DISCOVER_QUAR)
    if os.path.commonpath([qdir, root]) != root or not os.path.isdir(qdir):
        return {'ok': False, 'msg': '隔离目录不存在或已过期'}
    files = [os.path.join(qdir, f) for f in os.listdir(qdir)
             if os.path.isfile(os.path.join(qdir, f)) and not f.endswith('.part')]
    if not files:
        return {'ok': False, 'msg': '隔离区里没有可入库的文件'}
    src = files[0]
    name = os.path.basename(src)
    media = media_of(os.path.splitext(name)[1])
    if not media:
        return {'ok': False, 'msg': '这个文件类型不能入库：' + os.path.splitext(name)[1]}
    target = _unique_target(DISCOVER_DIR, name)
    try:
        shutil.move(src, target)
        ok = _index_output(target, media)
        bump_data()
        try:
            shutil.rmtree(qdir, ignore_errors=True)
        except Exception:
            pass
        item_id = 0
        try:
            con = connect()
            r = con.execute('SELECT id FROM items WHERE path=?', (target,)).fetchone()
            con.close()
            item_id = r[0] if r else 0
        except Exception:
            pass
        return {'ok': True, 'path': target, 'name': os.path.basename(target), 'id': item_id,
                'indexed': bool(ok), 'media': media, 'msg': '已入库'}
    except Exception as e:
        return {'ok': False, 'msg': '入库失败：' + str(e)[:180]}


def discover_thumb_path(url):
    url = (url or '').strip()
    if not url:
        raise ValueError('缺少预览地址')
    os.makedirs(DISCOVER_THUMB, exist_ok=True)
    p = _thumb_cache(url)
    if os.path.exists(p):
        return p
    data = _make_thumb_bytes(url)
    with open(p, 'wb') as f:
        f.write(data)
    return p


# ---------------- 检查更新 ----------------
UPDATE_REPO = 'junmaxxx/assetdock'
UPDATE_CACHE = os.path.join(IDX, 'update_cache.json')
UPDATE_LOG = os.path.join(IDX, '更新日志.txt')
UPDATE_TTL = 6 * 3600
UPD = {'phase': 'idle', 'done': 0, 'total': 0, 'msg': '', 'error': '', 'ver': ''}


def _ver_tuple(s):
    nums = re.findall(r'\d+', (s or '').lstrip('vV'))
    return tuple(int(x) for x in (nums + ['0', '0', '0'])[:3])


def _ssl_ctx():
    try:
        return ssl.create_default_context(cafile=_CA_BUNDLE) if _CA_BUNDLE else ssl.create_default_context()
    except Exception:
        return ssl._create_unverified_context()


def _gh_json(url, timeout=10):
    req = urllib.request.Request(url, headers={'User-Agent': 'AssetDock/' + APP_VERSION,
                                               'Accept': 'application/vnd.github+json'})
    with urllib.request.urlopen(req, timeout=timeout, context=_ssl_ctx()) as r:
        return json.loads(r.read().decode('utf-8'))


def _upd_log(msg):
    try:
        os.makedirs(IDX, exist_ok=True)
        with open(UPDATE_LOG, 'a', encoding='utf-8') as f:
            f.write('[%s] %s\n' % (time.strftime('%Y-%m-%d %H:%M:%S'), msg))
    except Exception:
        pass


def check_update(force=False):
    """查 GitHub 最新 release，结果缓存 6 小时；失败不抛异常，交给界面提示"""
    data = None
    try:
        with open(UPDATE_CACHE, 'r', encoding='utf-8') as f:
            c = json.load(f)
        if not force and time.time() - c.get('ts', 0) < UPDATE_TTL:
            data = c.get('data')
    except Exception:
        pass
    if data is None:
        try:
            j = _gh_json('https://api.github.com/repos/%s/releases/latest' % UPDATE_REPO)
            asset = {}
            for a in (j.get('assets') or []):
                if (a.get('name') or '').lower().endswith('.exe'):
                    asset = a
                    break
            data = {'latest': (j.get('tag_name') or '').lstrip('vV'),
                    'notes': (j.get('body') or '').strip(),
                    'published': j.get('published_at') or '',
                    'url': asset.get('browser_download_url') or '',
                    'size': int(asset.get('size') or 0),
                    'name': asset.get('name') or ''}
            with open(UPDATE_CACHE, 'w', encoding='utf-8') as f:
                json.dump({'ts': time.time(), 'data': data}, f, ensure_ascii=False)
        except Exception as e:
            return {'ok': False, 'current': APP_VERSION, 'latest': '', 'has_new': False,
                    'msg': '检查更新失败：' + str(e)[:90]}
    latest = data.get('latest', '')
    has = bool(latest) and _ver_tuple(latest) > _ver_tuple(APP_VERSION)
    return {'ok': True, 'current': APP_VERSION, 'latest': latest, 'has_new': has,
            'url': data.get('url', ''), 'size': data.get('size', 0),
            'name': data.get('name', ''), 'published': data.get('published', ''),
            'notes': (data.get('notes') or '')[:4000]}


def update_progress():
    d = dict(UPD)
    d['current'] = APP_VERSION
    return d


def update_install():
    if UPD['phase'] in ('downloading', 'installing'):
        return {'ok': False, 'msg': '已经在更新了'}
    if not getattr(sys, 'frozen', False):
        return {'ok': False, 'msg': '源码模式不自动安装，请手动运行安装包'}
    info = check_update()
    if not info.get('has_new') or not info.get('url'):
        return {'ok': False, 'msg': info.get('msg') or '没有可安装的新版本'}
    UPD.update(phase='downloading', done=0, total=int(info.get('size') or 0),
               msg='正在下载 ' + info['latest'], error='', ver=info['latest'])
    threading.Thread(target=_update_download, args=(info,), daemon=True).start()
    return {'ok': True, 'ver': info['latest']}


def _update_download(info):
    dest = os.path.join(tempfile.gettempdir(), 'assetdock-setup-v%s.exe' % info['latest'])
    try:
        _upd_log('开始下载 %s' % info['url'])
        req = urllib.request.Request(info['url'], headers={'User-Agent': 'AssetDock/' + APP_VERSION})
        with urllib.request.urlopen(req, timeout=60, context=_ssl_ctx()) as r, open(dest, 'wb') as f:
            total = int(r.headers.get('Content-Length') or info.get('size') or 0)
            UPD['total'] = total
            while True:
                chunk = r.read(256 * 1024)
                if not chunk:
                    break
                f.write(chunk)
                UPD['done'] += len(chunk)
        size = os.path.getsize(dest)
        if size < 1024 * 1024:
            raise RuntimeError('安装包下载不完整（%d 字节）' % size)
        _upd_log('下载完成 %d 字节，准备安装' % size)
        UPD.update(phase='installing', msg='正在安装，素材坞会自动重启')
        _run_installer(dest)
    except Exception as e:
        _upd_log('更新失败：%s' % e)
        UPD.update(phase='error', error='更新失败：' + str(e)[:120])


def _run_installer(setup):
    """用一个脱离的 bat 调安装包，装完再把素材坞拉起来；当前进程必须退出，否则 exe 被占用"""
    exe = os.path.abspath(sys.executable)
    bat = os.path.join(tempfile.gettempdir(), 'assetdock_update_%d.bat' % int(time.time()))
    lines = ['@echo off',
             'chcp 936 >nul',
             'timeout /t 2 /nobreak >nul',
             '"%s" /VERYSILENT /SUPPRESSMSGBOXES /NORESTART /NOCANCEL /SP-' % setup,
             'if exist "%s" start "" "%s"' % (exe, exe),
             'del "%%~f0"']
    with open(bat, 'w', encoding='gbk', errors='replace') as f:
        f.write('\r\n'.join(lines) + '\r\n')
    flags = 0x00000008 | 0x00000200  # DETACHED_PROCESS | CREATE_NEW_PROCESS_GROUP
    subprocess.Popen('cmd /c "%s"' % bat, creationflags=flags, close_fds=True, cwd=tempfile.gettempdir())
    time.sleep(0.8)
    os._exit(0)


# ---------------- 文件监听（增量入索引） ----------------
WATCH = {'on': False, 'thread': None, 'pending': set(), 'removed': set(),
         'lock': threading.Lock(), 'last_evt': 0.0, 'events': 0, 'indexed': 0,
         'last_batch': 0.0, 'last_msg': '', 'skipped': 0}
_watch_roots_cache = {'ts': 0, 'roots': [], 'skip': []}


def _watch_roots():
    """监听范围与扫描范围一致；每 10 分钟刷新一次规则，改了 扫描范围.txt 不用重启"""
    if time.time() - _watch_roots_cache['ts'] < 600 and _watch_roots_cache['roots']:
        return _watch_roots_cache['roots'], _watch_roots_cache['skip']
    roots = load_list('扫描范围.txt', default_roots())
    skip = [s.lower() for s in load_list('跳过目录.txt', DEFAULT_SKIP)]
    skip.append(os.path.abspath(BASE).lower() + os.sep)
    live = []
    for r in roots:
        low = os.path.abspath(r).lower().rstrip('\\') + '\\'
        if any(s in low for s in skip):
            continue
        if os.path.isdir(r):
            live.append(r)
    _watch_roots_cache.update(ts=time.time(), roots=live, skip=skip)
    return live, skip


def _watch_skipped(path, skip):
    low = path.lower()
    return any(s in low for s in skip)


def _watch_index_files(paths):
    """把新出现/改动过的文件写进索引，字段规则和 do_scan 完全一致"""
    if not paths:
        return 0
    con = connect()
    try:
        con.executescript(SCHEMA)
        run_id = con.execute('SELECT MAX(seen_run) FROM items').fetchone()[0] or 1
        rows = []
        for p in paths:
            fn = os.path.basename(p)
            if not fn or fn.startswith('~$') or fn.startswith('._'):
                continue
            ext = os.path.splitext(fn)[1]
            media = media_of(ext)
            if not media:
                continue
            try:
                st = os.stat(p)
            except OSError:
                continue
            if is_cloud_placeholder(st) or st.st_size <= 0:
                continue
            if ext.lower() == '.ts':
                try:
                    with open(p, 'rb') as fh:
                        if fh.read(1) != b'\x47':
                            continue
                except OSError:
                    continue
            rows.append((p, fn, ext.lower(), media, st.st_size, int(st.st_mtime),
                         location_of(p), guess_cat(p, media), sub_of(p, media), run_id))
        if rows:
            con.executemany(UPSERT_SQL, rows)
            con.commit()
        return len(rows)
    finally:
        con.close()


def _watch_drop_files(paths):
    if not paths:
        return 0
    con = connect()
    n = 0
    try:
        for p in paths:
            cur = con.execute('DELETE FROM items WHERE path=? OR path LIKE ?',
                              (p, p.rstrip('\\') + '\\%'))
            n += cur.rowcount or 0
        con.commit()
    finally:
        con.close()
    return n


def _watch_apply(pend, rem):
    roots, skip = _watch_roots()
    files = []
    for p in pend:
        if _watch_skipped(p, skip):
            continue
        if os.path.isdir(p):
            for dirpath, dirnames, filenames in os.walk(p):
                low = dirpath.lower().rstrip('\\') + '\\'
                dirnames[:] = [d for d in dirnames if not any(s in (low + d.lower() + '\\') for s in skip)]
                for fn in filenames:
                    files.append(os.path.join(dirpath, fn))
                if len(files) > 5000:
                    print('  监听：单个新目录超过 5000 个文件，先收前 5000，剩下的交给下次对账')
                    break
        elif os.path.exists(p):
            files.append(p)
    files = [f for f in files if not _watch_skipped(f, skip)]
    added = _watch_index_files(files)
    gone = _watch_drop_files([p for p in rem if not _watch_skipped(p, skip)])
    if added or gone:
        bump_data()
        WATCH['indexed'] += added
        WATCH['last_batch'] = time.time()
        WATCH['last_msg'] = '监听：新增/更新 %d，移除 %d' % (added, gone)
        print('· ' + WATCH['last_msg'])
        try:
            start_meta_index()
        except Exception:
            pass


def watch_status():
    return {'on': WATCH['on'], 'events': WATCH['events'], 'indexed': WATCH['indexed'],
            'pending': len(WATCH['pending']) + len(WATCH['removed']),
            'last_batch': WATCH['last_batch'], 'msg': WATCH['last_msg']}


def _watch_worker():
    while True:
        time.sleep(1.5)
        pend = rem = None
        with WATCH['lock']:
            if not WATCH['pending'] and not WATCH['removed']:
                continue
            quiet = time.time() - WATCH['last_evt'] >= 1.5
            overdue = time.time() - (WATCH['last_batch'] or 0) >= 3.0
            if not (quiet or overdue):
                continue
            pend = list(WATCH['pending'])[:4000]
            rem = list(WATCH['removed'])[:4000]
            WATCH['pending'].difference_update(pend)
            WATCH['removed'].difference_update(rem)
        try:
            _watch_apply(pend, rem)
        except Exception as e:
            print('  监听处理失败：%s' % e)
        finally:
            WATCH['last_batch'] = time.time()


def start_watch():
    """起 ReadDirectoryChangesW 监听；没装 watchdog 就静默退回定时补扫"""
    if WATCH['thread']:
        return False
    try:
        from watchdog.observers import Observer
        from watchdog.events import FileSystemEventHandler
    except Exception as e:
        print('· 文件监听不可用（%s），继续用定时补扫' % e)
        return False
    roots, skip = _watch_roots()
    if not roots:
        print('· 文件监听：没有可监听的范围')
        return False

    class _H(FileSystemEventHandler):
        def on_any_event(self, ev):
            try:
                if ev.event_type in ('opened', 'closed', 'closed_no_write'):
                    return
                if ev.is_directory:
                    # 只有新建目录才值得进去抓一遍；目录的 modified 事件太吵（根目录被写一下就是一次）
                    if ev.event_type != 'created':
                        return
                elif not media_of(os.path.splitext(ev.src_path)[1]):
                    return
                with WATCH['lock']:
                    WATCH['last_evt'] = time.time()
                    WATCH['events'] += 1
                    if ev.event_type == 'deleted':
                        WATCH['removed'].add(ev.src_path)
                    elif ev.event_type == 'moved':
                        WATCH['removed'].add(ev.src_path)
                        if ev.dest_path:
                            WATCH['pending'].add(ev.dest_path)
                    else:
                        WATCH['pending'].add(ev.src_path)
            except Exception:
                pass

    try:
        obs = Observer(timeout=1)
        h = _H()
        for r in roots:
            obs.schedule(h, r, recursive=True)
        obs.daemon = True
        obs.start()
    except Exception as e:
        print('· 文件监听启动失败：%s' % e)
        return False
    WATCH['on'] = True
    WATCH['last_batch'] = time.time()
    threading.Thread(target=_watch_worker, daemon=True).start()
    WATCH['thread'] = True
    print('· 文件监听已开启：' + '、'.join(roots))
    return True


# ================= v2.2.5 云空间（CloudBase 云存储） =================
CLOUD_CFG = os.path.join(IDX, '云空间配置.json')
CLOUD_DL_DIR = os.path.join(EXPORT_DIR, '云空间下载')
CLOUD_MAX_FILE = 200 * 1024 * 1024
CLOUD_JOB = {'running': False, 'phase': 'idle', 'done': 0, 'total': 0, 'ok': 0, 'failed': 0,
             'skipped': 0, 'bytes': 0, 'msg': '', 'error': '', 't0': 0, 'cancel': False}
CLOUD_LOCK = threading.Lock()
_CLOUD_MEM = {'devices_ts': 0, 'devices': None, 'lib_ts': 0, 'lib': None}

CLOUD_GUIDE = """素材坞 · 云空间接入说明（给别人用）

每个人用他自己的腾讯云账号建一个自己的云开发（CloudBase）环境，素材数据只存在他自己的环境里，彼此看不到。

步骤：
1. 打开腾讯云开发控制台 https://tcb.cloud.tencent.com/dev ，用微信/QQ 登录并开通一个环境（个人版即可）。
   记下环境 ID（形如 xxx-xxxxxxxx，在控制台左上角/环境列表里）。
2. 在控制台「身份认证 / API Key」里创建一个 API Key（服务端密钥，不要发给别人）。
3. 打开素材坞 → 顶部「筛选/工具」→「云空间」，把 环境 ID 和 API Key 填进「接入我的环境」，点「测试并启用」。
4. 第一次接入的这台设备会自动成为这个云空间的「拥有者设备」。
5. 其他设备（比如另一台电脑）用同一个环境 ID + API Key 接入时，会出现在「我的设备 → 待批准」里，
   在拥有者设备上点「批准」，这台设备才能读写云空间。

说明：
- 云空间 = 你 CloudBase 环境里的云存储（assetdock/<空间名>/ 目录），只存你主动上传的素材和元数据。
- 拥有者设备可随时在「我的设备」里移除/拒绝别的设备；本机云空间默认只给已批准设备用。
- 每个使用者的环境 ID、API Key 只保存在他自己电脑的 00_索引\\云空间配置.json 里。
"""


def _cloud_load():
    try:
        with open(CLOUD_CFG, 'r', encoding='utf-8') as f:
            d = json.load(f)
        return d if isinstance(d, dict) else {}
    except Exception:
        return {}


def _cloud_save(d):
    try:
        os.makedirs(IDX, exist_ok=True)
        tmp = CLOUD_CFG + '.tmp'
        with open(tmp, 'w', encoding='utf-8') as f:
            json.dump(d, f, ensure_ascii=False, indent=2)
        os.replace(tmp, CLOUD_CFG)
        return True
    except Exception:
        return False


def _cloud_this_device_name():
    try:
        import platform
        return (platform.node() or '我的电脑')[:32]
    except Exception:
        return '我的电脑'


def _cloud_device_id(cfg=None):
    cfg = cfg if cfg is not None else _cloud_load()
    did = cfg.get('deviceId') or ''
    if not did:
        did = uuid.uuid4().hex[:12]
        cfg['deviceId'] = did
        if not cfg.get('deviceName'):
            cfg['deviceName'] = _cloud_this_device_name()
        _cloud_save(cfg)
    return did


def _cloud_space(cfg):
    return cfg.get('space') or 'main'


def _cloud_api(cfg, path, body, timeout=30):
    """调用 CloudBase HTTP API，返回 (status, parsed_or_text)"""
    req = urllib.request.Request('https://%s.api.tcloudbasegateway.com%s' % (cfg['envId'], path),
                                 data=json.dumps(body, ensure_ascii=False).encode('utf-8'), method='POST')
    req.add_header('Authorization', 'Bearer ' + cfg['apiKey'])
    req.add_header('Content-Type', 'application/json')
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=_ssl_ctx()) as r:
            txt = r.read().decode('utf-8', 'replace')
            try:
                return r.status, json.loads(txt)
            except Exception:
                return r.status, txt
    except urllib.error.HTTPError as e:
        txt = e.read().decode('utf-8', 'replace')
        try:
            return e.code, json.loads(txt)
        except Exception:
            return e.code, txt
    except Exception as e:
        return -1, str(e)


def _cloud_obj_id(cfg, object_id):
    return 'cloud://%s.%s/%s' % (cfg['envId'], cfg.get('bucket') or '', object_id)


def _cloud_upload_info(cfg, object_id):
    st, r = _cloud_api(cfg, '/v1/storages/get-objects-upload-info', [{'objectId': object_id}])
    if st != 200 or not isinstance(r, list) or not r or r[0].get('code'):
        if isinstance(r, list) and r:
            return None, r[0].get('message') or ('HTTP %s' % st)
        if isinstance(r, dict):
            return None, r.get('message') or ('HTTP %s' % st)
        return None, ('HTTP %s' % st) if st != 200 else '云端返回异常'
    info = r[0]
    cid = info.get('cloudObjectId') or ''
    if cid.startswith('cloud://') and not cfg.get('bucket'):
        try:
            cfg['bucket'] = cid[len('cloud://'):].split('/', 1)[0].split('.', 1)[1]
            _cloud_save(cfg)
        except Exception:
            pass
    return info, ''


def _cloud_put_bytes(cfg, object_id, data, ctype='application/octet-stream', timeout=60):
    info, err = _cloud_upload_info(cfg, object_id)
    if not info:
        return False, '获取上传地址失败：' + err
    req = urllib.request.Request(info['uploadUrl'], data=data, method='PUT')
    req.add_header('Authorization', info.get('authorization', ''))
    req.add_header('X-Cos-Security-Token', info.get('token', ''))
    req.add_header('X-Cos-Meta-Fileid', info.get('cloudObjectMeta', ''))
    req.add_header('Content-Type', ctype)
    try:
        with urllib.request.urlopen(req, timeout=timeout, context=_ssl_ctx()) as resp:
            resp.read()
        return True, ''
    except urllib.error.HTTPError as e:
        return False, '上传失败 HTTP %s' % e.code
    except Exception as e:
        return False, '上传失败：%s' % str(e)[:120]


def _cloud_put_file(cfg, object_id, path, timeout=600):
    info, err = _cloud_upload_info(cfg, object_id)
    if not info:
        return False, '获取上传地址失败：' + err
    import http.client
    u = urlparse(info['uploadUrl'])
    try:
        conn = http.client.HTTPSConnection(u.hostname, u.port or 443, timeout=timeout, context=_ssl_ctx())
        q = u.path + (('?' + u.query) if u.query else '')
        size = os.path.getsize(path)
        conn.putrequest('PUT', q)
        conn.putheader('Authorization', info.get('authorization', ''))
        conn.putheader('X-Cos-Security-Token', info.get('token', ''))
        conn.putheader('X-Cos-Meta-Fileid', info.get('cloudObjectMeta', ''))
        conn.putheader('Content-Type', 'application/octet-stream')
        conn.putheader('Content-Length', str(size))
        conn.endheaders()
        with open(path, 'rb') as f:
            while True:
                chunk = f.read(256 * 1024)
                if not chunk:
                    break
                conn.send(chunk)
        resp = conn.getresponse()
        body = resp.read()
        conn.close()
        if 200 <= resp.status < 300:
            return True, ''
        return False, '上传失败 HTTP %s %s' % (resp.status, body[:100])
    except Exception as e:
        return False, '上传失败：%s' % str(e)[:120]


def _cloud_download_url(cfg, object_id, timeout=30):
    url = ''
    if object_id.endswith('.json'):
        return 'https://%s.storage.tcloudbase.com/%s?t=%d' % (cfg['envId'], quote(object_id, safe='/'), int(time.time() * 1000))
    if cfg.get('bucket'):
        st, r = _cloud_api(cfg, '/v1/storages/get-objects-download-info',
                           [{'cloudObjectId': _cloud_obj_id(cfg, object_id)}], timeout=timeout)
        if st == 200 and isinstance(r, list) and r and not r[0].get('code'):
            url = r[0].get('downloadUrl') or ''
    if not url:
        url = 'https://%s.storage.tcloudbase.com/%s' % (cfg['envId'], quote(object_id, safe='/'))
    return url


def _cloud_get_bytes(cfg, object_id, timeout=60):
    url = _cloud_download_url(cfg, object_id)
    try:
        req = urllib.request.Request(url, headers={'User-Agent': 'AssetDock/' + APP_VERSION})
        with urllib.request.urlopen(req, timeout=timeout, context=_ssl_ctx()) as resp:
            return resp.read()
    except Exception:
        return None


def _cloud_get_to_file(cfg, object_id, target, timeout=600):
    import http.client
    url = _cloud_download_url(cfg, object_id)
    u = urlparse(url)
    try:
        os.makedirs(os.path.dirname(target), exist_ok=True)
        conn = http.client.HTTPSConnection(u.hostname, u.port or 443, timeout=timeout, context=_ssl_ctx())
        q = u.path + (('?' + u.query) if u.query else '')
        conn.request('GET', q, headers={'User-Agent': 'AssetDock/' + APP_VERSION})
        resp = conn.getresponse()
        if resp.status != 200:
            body = resp.read()[:120]
            conn.close()
            return False, '下载失败 HTTP %s %s' % (resp.status, body.decode('utf-8', 'replace'))
        tmp = target + '.part'
        with open(tmp, 'wb') as f:
            while True:
                chunk = resp.read(256 * 1024)
                if not chunk:
                    break
                f.write(chunk)
        conn.close()
        os.replace(tmp, target)
        return True, ''
    except Exception as e:
        return False, '下载失败：%s' % str(e)[:120]


def _cloud_delete_objects(cfg, object_ids):
    if not object_ids:
        return True, ''
    st, r = _cloud_api(cfg, '/v1/storages/delete-objects',
                       [{'cloudObjectId': _cloud_obj_id(cfg, o)} for o in object_ids])
    if st != 200:
        return False, '删除失败 HTTP %s' % st
    return True, ''


def _cloud_devices(cfg, force=False):
    now = time.time()
    if not force and _CLOUD_MEM['devices'] is not None and now - _CLOUD_MEM['devices_ts'] < 20:
        return _CLOUD_MEM['devices']
    raw = _cloud_get_bytes(cfg, 'assetdock/%s/devices.json' % _cloud_space(cfg))
    reg = None
    if raw:
        try:
            reg = json.loads(raw.decode('utf-8'))
        except Exception:
            reg = None
    if not (isinstance(reg, dict) and isinstance(reg.get('devices'), list)):
        reg = None
    if reg is not None:
        _CLOUD_MEM['devices'] = reg
        _CLOUD_MEM['devices_ts'] = now
    else:
        reg = _CLOUD_MEM['devices']
    return reg


def _cloud_devices_save(cfg, reg):
    reg['updatedAt'] = int(time.time())
    ok, err = _cloud_put_bytes(cfg, 'assetdock/%s/devices.json' % _cloud_space(cfg),
                               json.dumps(reg, ensure_ascii=False, indent=2).encode('utf-8'), 'application/json')
    if ok:
        _CLOUD_MEM['devices'] = reg
        _CLOUD_MEM['devices_ts'] = time.time()
    return ok, err


def _cloud_lib(cfg, force=False, lib=None):
    now = time.time()
    if lib is None and not force and _CLOUD_MEM['lib'] is not None and now - _CLOUD_MEM['lib_ts'] < 30:
        return _CLOUD_MEM['lib']
    if lib is None:
        raw = _cloud_get_bytes(cfg, 'assetdock/%s/library.json' % _cloud_space(cfg))
        lib = None
        if raw:
            try:
                lib = json.loads(raw.decode('utf-8'))
            except Exception:
                lib = None
        if not (isinstance(lib, dict) and isinstance(lib.get('files'), dict)):
            lib = {'format': 'assetdock-cloud-v1', 'space': _cloud_space(cfg), 'files': {}}
    _CLOUD_MEM['lib'] = lib
    _CLOUD_MEM['lib_ts'] = now
    return lib


def _cloud_lib_save(cfg, lib):
    lib['updatedAt'] = int(time.time())
    lib['space'] = _cloud_space(cfg)
    ok, err = _cloud_put_bytes(cfg, 'assetdock/%s/library.json' % _cloud_space(cfg),
                               json.dumps(lib, ensure_ascii=False).encode('utf-8'), 'application/json')
    if ok:
        _CLOUD_MEM['lib'] = lib
        _CLOUD_MEM['lib_ts'] = time.time()
    return ok, err


def _cloud_guard(cfg=None, force=True):
    cfg = cfg if cfg is not None else _cloud_load()
    if not cfg.get('envId') or not cfg.get('apiKey'):
        return False, '云空间还没配置：先填环境 ID 和 API Key，点「测试并启用」'
    reg = _cloud_devices(cfg, force=force)
    if not reg:
        return False, '连不上云空间或云端设备表不存在，请重新点「测试并启用」'
    did = cfg.get('deviceId') or _cloud_device_id(cfg)
    me = next((x for x in reg.get('devices', []) if x.get('id') == did), None)
    if not me:
        return False, '这台设备还没登记，请重新点「测试并启用」'
    if me.get('status') != 'approved':
        return False, '这台设备正在等待拥有者批准：在已批准的设备上打开「云空间 → 我的设备」点批准'
    return True, ''


def cloud_setup(envId, apiKey):
    envId = (envId or '').strip()
    apiKey = (apiKey or '').strip()
    if not envId or not apiKey:
        return {'ok': False, 'msg': '请填写环境 ID 和 API Key'}
    if not re.match(r'^[A-Za-z0-9\-_.]+$', envId):
        return {'ok': False, 'msg': '环境 ID 格式不对（形如 xxx-xxxxxxxx）'}
    if any(c in apiKey for c in ' \r\n\t'):
        return {'ok': False, 'msg': 'API Key 里有空格或换行，请重新复制'}
    cfg = _cloud_load()
    cfg.update({'envId': envId, 'apiKey': apiKey, 'enabled': True})
    if not cfg.get('space'):
        cfg['space'] = 'main'
    if not cfg.get('deviceId'):
        cfg['deviceId'] = uuid.uuid4().hex[:12]
    if not cfg.get('deviceName'):
        cfg['deviceName'] = _cloud_this_device_name()
    cfg.pop('bucket', None)
    info, err = _cloud_upload_info(cfg, 'assetdock/%s/__ping__' % _cloud_space(cfg))
    if not info:
        if '401' in err or 'invalid' in err.lower() or 'Credentials' in err:
            return {'ok': False, 'msg': 'API Key 无效或已过期（' + err[:80] + '）'}
        return {'ok': False, 'msg': '连接失败：' + err[:140]}
    cfg['updatedAt'] = int(time.time())
    _cloud_save(cfg)
    _CLOUD_MEM['devices'] = None
    _CLOUD_MEM['lib'] = None
    now = int(time.time())
    did, name = cfg['deviceId'], cfg['deviceName']
    reg = _cloud_devices(cfg, force=True)
    if not reg:
        reg = {'space': _cloud_space(cfg), 'ownerDevice': did, 'updatedAt': now,
               'devices': [{'id': did, 'name': name, 'status': 'approved', 'role': 'owner',
                            'addedAt': now, 'lastSeen': now}]}
        ok, err2 = _cloud_devices_save(cfg, reg)
        if not ok:
            return {'ok': False, 'msg': '设备表写入失败：' + err2}
        return {'ok': True, 'status': 'owner', 'msg': '已连接，这台设备是云空间的拥有者设备'}
    devs = reg.setdefault('devices', [])
    me = next((d for d in devs if d.get('id') == did), None)
    if not me:
        devs.append({'id': did, 'name': name, 'status': 'pending', 'role': 'member',
                     'addedAt': now, 'lastSeen': now})
        ok, err2 = _cloud_devices_save(cfg, reg)
        if not ok:
            return {'ok': False, 'msg': '登记设备失败：' + err2}
        return {'ok': True, 'status': 'pending',
                'msg': '已连接。这是新设备，需要先在拥有者设备的「云空间 → 我的设备」里批准'}
    me['lastSeen'] = now
    if not me.get('name'):
        me['name'] = name
    ok, err2 = _cloud_devices_save(cfg, reg)
    if not ok:
        return {'ok': False, 'msg': '更新设备状态失败：' + err2}
    if me.get('status') != 'approved':
        return {'ok': True, 'status': me.get('status') or 'pending',
                'msg': '这台设备还在等待拥有者批准'}
    return {'ok': True, 'status': 'approved', 'role': me.get('role') or 'member',
            'msg': '已连接云空间'}


def cloud_status():
    cfg = _cloud_load()
    _far = (not _CLOUD_MEM['devices']) or (time.time() - _CLOUD_MEM['devices_ts'] > 10)
    out = {'ok': True, 'configured': bool(cfg.get('envId') and cfg.get('apiKey')),
           'envId': cfg.get('envId') or '', 'space': _cloud_space(cfg),
           'deviceId': cfg.get('deviceId') or '', 'deviceName': cfg.get('deviceName') or _cloud_this_device_name(),
           'keyTail': (cfg.get('apiKey') or '')[-4:], 'role': '', 'approved': False, 'isOwner': False,
           'ownerDevice': '', 'devices': [], 'pending': 0, 'isOwnerDevice': False,
           'library': {'count': 0, 'bytes': 0, 'updatedAt': 0}, 'job': dict(CLOUD_JOB),
           'downloadDir': CLOUD_DL_DIR, 'maxFile': CLOUD_MAX_FILE, 'msg': ''}
    if not out['configured']:
        out['msg'] = '还没接入云空间'
        return out
    reg = _cloud_devices(cfg, force=_far)
    if not reg:
        out['msg'] = '连不上云空间或云端设备表不存在，请重新点「测试并启用」'
        return out
    did = cfg.get('deviceId') or _cloud_device_id(cfg)
    devs = reg.get('devices', [])
    me = next((d for d in devs if d.get('id') == did), None)
    out['role'] = (me or {}).get('role') or 'guest'
    out['approved'] = bool(me and me.get('status') == 'approved')
    out['isOwner'] = bool(me and me.get('role') == 'owner')
    out['ownerDevice'] = reg.get('ownerDevice') or ''
    out['isOwnerDevice'] = out['isOwner']
    out['devices'] = [{'id': d.get('id'), 'name': d.get('name') or '', 'status': d.get('status') or '',
                       'role': d.get('role') or '', 'addedAt': d.get('addedAt') or 0,
                       'lastSeen': d.get('lastSeen') or 0, 'me': d.get('id') == did} for d in devs]
    out['pending'] = sum(1 for d in devs if d.get('status') == 'pending')
    if out['approved']:
        lib = _cloud_lib(cfg) or {'files': {}}
        fl = list((lib.get('files') or {}).values())
        out['library'] = {'count': len(fl), 'bytes': sum(int(x.get('size') or 0) for x in fl),
                          'updatedAt': lib.get('updatedAt') or 0}
        out['msg'] = '已连接'
    elif me:
        out['msg'] = '等待拥有者批准这台设备'
    else:
        out['msg'] = '这台设备还没登记'
    return out


def cloud_device_action(action, did):
    cfg = _cloud_load()
    ok, msg = _cloud_guard(cfg)
    if not ok:
        return {'ok': False, 'msg': msg}
    reg = _cloud_devices(cfg, force=True)
    if not reg:
        return {'ok': False, 'msg': '云端设备表不存在'}
    my = cfg.get('deviceId')
    devs = reg.get('devices', [])
    mine = next((d for d in devs if d.get('id') == my), None)
    if not mine or mine.get('role') != 'owner':
        return {'ok': False, 'msg': '只有拥有者设备能管理设备'}
    tgt = next((d for d in devs if d.get('id') == did), None)
    if not tgt:
        return {'ok': False, 'msg': '没有这台设备'}
    if tgt.get('role') == 'owner' or tgt.get('id') == my:
        return {'ok': False, 'msg': '拥有者设备不能移除或拒绝自己'}
    if action == 'approve':
        tgt['status'] = 'approved'
    elif action in ('deny', 'remove'):
        devs.remove(tgt)
    else:
        return {'ok': False, 'msg': '未知操作'}
    ok2, err = _cloud_devices_save(cfg, reg)
    if not ok2:
        return {'ok': False, 'msg': '保存失败：' + err}
    return {'ok': True, 'msg': '已批准' if action == 'approve' else '已移除', 'status': cloud_status()}


def cloud_library():
    cfg = _cloud_load()
    ok, msg = _cloud_guard(cfg)
    if not ok:
        return {'ok': False, 'msg': msg, 'files': [], 'count': 0, 'bytes': 0}
    lib = _cloud_lib(cfg) or {'files': {}}
    fl = list((lib.get('files') or {}).values())
    fl.sort(key=lambda x: x.get('uploadedAt') or 0, reverse=True)
    return {'ok': True, 'files': fl, 'count': len(fl), 'bytes': sum(int(x.get('size') or 0) for x in fl),
            'updatedAt': lib.get('updatedAt') or 0, 'space': _cloud_space(cfg), 'envId': cfg.get('envId') or ''}


def _cloud_job(**kw):
    CLOUD_JOB.update(kw)


def _cloud_collect_rows(ids=None, scope=''):
    con = connect()
    try:
        if scope == 'fav':
            rows = con.execute('SELECT i.id,i.path,i.name,i.ext,i.media,i.size,i.mtime,i.sha FROM items i '
                               'JOIN fav f ON f.item_id=i.id ORDER BY f.created_at DESC').fetchall()
        elif ids:
            ph = ','.join('?' * len(ids))
            rows = con.execute('SELECT id,path,name,ext,media,size,mtime,sha FROM items WHERE id IN (%s)' % ph,
                               list(ids)).fetchall()
        elif scope == 'recent':
            rows = con.execute('SELECT id,path,name,ext,media,size,mtime,sha FROM items '
                               'ORDER BY mtime DESC LIMIT 200').fetchall()
        else:
            rows = []
    finally:
        con.close()
    return rows


def cloud_start_upload(body):
    cfg = _cloud_load()
    ok, msg = _cloud_guard(cfg)
    if not ok:
        return {'ok': False, 'msg': msg}
    if CLOUD_JOB.get('running'):
        return {'ok': False, 'msg': '上一批还在上传，等它跑完'}
    scope = (body.get('scope') or '').strip()
    _iv = body.get('ids')
    ids = [int(x) for x in _iv] if isinstance(_iv, list) else parse_ids(_iv or '', 5000)
    if not scope and not ids:
        return {'ok': False, 'msg': '先选要上传的素材（或选「收藏」）'}
    rows = _cloud_collect_rows(ids=ids, scope=scope)
    if not rows:
        return {'ok': False, 'msg': '收藏夹是空的，或选中的素材不在索引里'}
    with CLOUD_LOCK:
        CLOUD_JOB.update(running=True, phase='uploading', done=0, total=len(rows), ok=0, failed=0,
                         skipped=0, bytes=0, msg='准备上传…', error='', t0=time.time(), cancel=False)
    threading.Thread(target=_cloud_upload_worker, args=(cfg, [tuple(r) for r in rows]), daemon=True).start()
    return {'ok': True, 'msg': '开始上传 %d 项' % len(rows), 'job': dict(CLOUD_JOB)}


def _cloud_upload_worker(cfg, rows):
    total = len(rows)
    try:
        lib = _cloud_lib(cfg, force=True)
        con = connect()
        dirty = 0
        for n, (iid, path, name, ext, media, size, mtime, sha) in enumerate(rows, 1):
            if CLOUD_JOB.get('cancel'):
                CLOUD_JOB['msg'] = '已停止'
                break
            CLOUD_JOB['msg'] = '(%d/%d) %s' % (n, total, name or os.path.basename(path or ''))
            try:
                if not path or not os.path.exists(path):
                    CLOUD_JOB['failed'] += 1
                    continue
                size = os.path.getsize(path)
                if size > CLOUD_MAX_FILE:
                    CLOUD_JOB['skipped'] += 1
                    continue
                if not sha:
                    sha = sha256_file(path)
                    try:
                        con.execute('UPDATE items SET sha=? WHERE id=?', (sha, iid))
                        con.commit()
                    except Exception:
                        pass
                ent = (lib.get('files') or {}).get(sha)
                if ent and int(ent.get('size') or 0) == size:
                    CLOUD_JOB['skipped'] += 1
                    continue
                ext2 = (ext or os.path.splitext(path)[1] or '').lower()
                object_id = 'assetdock/%s/files/%s/%s%s' % (_cloud_space(cfg), sha[:2], sha, ext2)
                ok, err = _cloud_put_file(cfg, object_id, path)
                if not ok:
                    CLOUD_JOB['failed'] += 1
                    CLOUD_JOB['msg'] = err[:100]
                    continue
                tags = [r[0] for r in con.execute(
                    'SELECT t.name FROM item_tags it JOIN tags t ON t.id=it.tag_id WHERE it.item_id=?', (iid,)).fetchall()]
                fav = 1 if con.execute('SELECT 1 FROM fav WHERE item_id=?', (iid,)).fetchone() else 0
                cols = [r[0] for r in con.execute(
                    'SELECT c.name FROM collection_items ci JOIN collections c ON c.id=ci.collection_id '
                    'WHERE ci.item_id=?', (iid,)).fetchall()]
                lib.setdefault('files', {})[sha] = {
                    'sha': sha, 'name': name or os.path.basename(path), 'ext': ext2, 'media': media or '',
                    'size': size, 'mtime': mtime or 0, 'objectId': object_id, 'path': path,
                    'tags': tags, 'fav': fav, 'cols': cols,
                    'uploadedAt': int(time.time()), 'device': cfg.get('deviceName') or ''}
                CLOUD_JOB['ok'] += 1
                CLOUD_JOB['bytes'] += size
                dirty += 1
                if dirty >= 5:
                    _cloud_lib_save(cfg, lib)
                    dirty = 0
            except Exception as e:
                CLOUD_JOB['failed'] += 1
                CLOUD_JOB['msg'] = str(e)[:100]
            finally:
                CLOUD_JOB['done'] = n
        _cloud_lib_save(cfg, lib)
        con.close()
        CLOUD_JOB['phase'] = 'done'
        CLOUD_JOB['msg'] = '上传完成：成功 %d，已存在跳过 %d，失败 %d' % (
            CLOUD_JOB['ok'], CLOUD_JOB['skipped'], CLOUD_JOB['failed'])
    except Exception as e:
        CLOUD_JOB['phase'] = 'error'
        CLOUD_JOB['error'] = str(e)[:160]
        CLOUD_JOB['msg'] = '上传失败：' + str(e)[:100]
    finally:
        CLOUD_JOB['running'] = False


def cloud_download(sha):
    cfg = _cloud_load()
    ok, msg = _cloud_guard(cfg)
    if not ok:
        return {'ok': False, 'msg': msg}
    sha = (sha or '').strip()
    lib = _cloud_lib(cfg, force=True) or {'files': {}}
    ent = (lib.get('files') or {}).get(sha)
    if not ent:
        return {'ok': False, 'msg': '云空间里没有这个文件'}
    os.makedirs(CLOUD_DL_DIR, exist_ok=True)
    target = _unique_target(CLOUD_DL_DIR, ent.get('name') or (sha[:12] + (ent.get('ext') or '')))
    object_id = ent.get('objectId') or ('assetdock/%s/files/%s/%s%s' % (
        _cloud_space(cfg), sha[:2], sha, (ent.get('ext') or '').lower()))
    ok2, err = _cloud_get_to_file(cfg, object_id, target)
    if not ok2:
        return {'ok': False, 'msg': err}
    media = ent.get('media') or media_of(os.path.splitext(target)[1]) or '文件'
    _index_output(target, media)
    bump_data()
    return {'ok': True, 'path': target, 'name': os.path.basename(target), 'msg': '已下载到 ' + target}


def cloud_delete(sha):
    cfg = _cloud_load()
    ok, msg = _cloud_guard(cfg)
    if not ok:
        return {'ok': False, 'msg': msg}
    sha = (sha or '').strip()
    lib = _cloud_lib(cfg, force=True) or {'files': {}}
    ent = (lib.get('files') or {}).get(sha)
    if not ent:
        return {'ok': False, 'msg': '云空间里没有这个文件'}
    object_id = ent.get('objectId') or ('assetdock/%s/files/%s/%s%s' % (
        _cloud_space(cfg), sha[:2], sha, (ent.get('ext') or '').lower()))
    ok2, err = _cloud_delete_objects(cfg, [object_id])
    if not ok2:
        return {'ok': False, 'msg': err}
    lib.get('files', {}).pop(sha, None)
    ok3, err3 = _cloud_lib_save(cfg, lib)
    if not ok3:
        return {'ok': False, 'msg': '云端清单更新失败：' + err3}
    return {'ok': True, 'msg': '已从云空间删除'}


def _meta_collect(con):
    rows = con.execute(
        "SELECT i.id,i.sha,i.path,i.name,i.size,i.exported_at,"
        "(SELECT group_concat(t.name,'|') FROM item_tags it JOIN tags t ON t.id=it.tag_id "
        "WHERE it.item_id=i.id) tags,"
        "(SELECT 1 FROM fav f WHERE f.item_id=i.id) fav,"
        "(SELECT group_concat(c.name,'|') FROM collection_items ci JOIN collections c ON c.id=ci.collection_id "
        "WHERE ci.item_id=i.id) cols "
        "FROM items i WHERE i.exported_at>0 OR EXISTS(SELECT 1 FROM item_tags it WHERE it.item_id=i.id) "
        "OR EXISTS(SELECT 1 FROM fav f WHERE f.item_id=i.id) "
        "OR EXISTS(SELECT 1 FROM collection_items ci WHERE ci.item_id=i.id)").fetchall()
    items = []
    for iid, sha, path, name, size, exported, tags, fav, cols in rows:
        items.append({'sha': sha or '', 'path': path or '', 'name': name or '', 'size': size or 0,
                      'tags': [x for x in (tags or '').split('|') if x],
                      'fav': bool(fav), 'collections': [x for x in (cols or '').split('|') if x],
                      'exported_at': exported or 0})
    return items


def _meta_apply(con, items):
    now = int(time.time())
    added_tags = added_fav = added_cols = 0
    matched = 0
    for it in items[:50000]:
        if not isinstance(it, dict):
            continue
        iid = None
        sha = (it.get('sha') or '').strip()
        path = (it.get('path') or '').strip()
        if sha:
            r = con.execute('SELECT id FROM items WHERE sha=? LIMIT 1', (sha,)).fetchone()
            if r:
                iid = r[0]
        if not iid and path:
            r = con.execute('SELECT id FROM items WHERE path=? LIMIT 1', (path,)).fetchone()
            if r:
                iid = r[0]
        if not iid:
            continue
        matched += 1
        for tag in (it.get('tags') or []):
            tag = str(tag).strip()[:24]
            if not tag:
                continue
            con.execute('INSERT OR IGNORE INTO tags(name) VALUES(?)', (tag,))
            tid = con.execute('SELECT id FROM tags WHERE name=?', (tag,)).fetchone()[0]
            if con.execute('INSERT OR IGNORE INTO item_tags(item_id,tag_id) VALUES(?,?)',
                           (iid, tid)).rowcount:
                added_tags += 1
        if it.get('fav'):
            if con.execute('INSERT OR IGNORE INTO fav(item_id,created_at) VALUES(?,?)',
                           (iid, now)).rowcount:
                added_fav += 1
        for cname in (it.get('collections') or []):
            cname = str(cname).strip()[:40]
            if not cname:
                continue
            con.execute('INSERT OR IGNORE INTO collections(name,created_at,updated_at) VALUES(?,?,?)',
                        (cname, now, now))
            cid = con.execute('SELECT id FROM collections WHERE name=?', (cname,)).fetchone()[0]
            if con.execute('INSERT OR IGNORE INTO collection_items(collection_id,item_id,added_at) VALUES(?,?,?)',
                           (cid, iid, now)).rowcount:
                added_cols += 1
        exported = int(it.get('exported_at') or 0)
        if exported:
            con.execute('UPDATE items SET exported_at=MAX(COALESCE(exported_at,0),?) WHERE id=?',
                        (exported, iid))
    return {'matched': matched, 'tags': added_tags, 'fav': added_fav, 'collections': added_cols}


def _meta_key(it):
    sha = (it.get('sha') or '').strip()
    if sha and not sha.startswith('!'):
        return 's:' + sha
    return 'p:' + (it.get('path') or '').strip()


def _meta_union(a, b):
    out = {}
    for it in (a or []) + (b or []):
        if not isinstance(it, dict):
            continue
        k = _meta_key(it)
        cur = out.get(k)
        if not cur:
            out[k] = {'sha': it.get('sha') or '', 'path': it.get('path') or '', 'name': it.get('name') or '',
                      'size': it.get('size') or 0, 'tags': list(it.get('tags') or []),
                      'fav': bool(it.get('fav')), 'collections': list(it.get('collections') or []),
                      'exported_at': int(it.get('exported_at') or 0)}
            continue
        for t in (it.get('tags') or []):
            if t not in cur['tags']:
                cur['tags'].append(t)
        for c in (it.get('collections') or []):
            if c not in cur['collections']:
                cur['collections'].append(c)
        cur['fav'] = bool(cur['fav'] or it.get('fav'))
        cur['exported_at'] = max(cur['exported_at'], int(it.get('exported_at') or 0))
        if not cur.get('sha') and it.get('sha'):
            cur['sha'] = it.get('sha')
        if not cur.get('path') and it.get('path'):
            cur['path'] = it.get('path')
    return list(out.values())


def cloud_meta_push():
    cfg = _cloud_load()
    ok, msg = _cloud_guard(cfg)
    if not ok:
        return {'ok': False, 'msg': msg}
    con = connect()
    local = _meta_collect(con)
    con.close()
    raw = _cloud_get_bytes(cfg, 'assetdock/%s/meta.json' % _cloud_space(cfg))
    remote = []
    if raw:
        try:
            remote = (json.loads(raw.decode('utf-8')) or {}).get('items') or []
        except Exception:
            remote = []
    merged = _meta_union(remote, local)
    doc = {'format': 'assetdock-meta-v1', 'updatedAt': int(time.time()), 'items': merged}
    ok2, err = _cloud_put_bytes(cfg, 'assetdock/%s/meta.json' % _cloud_space(cfg),
                                json.dumps(doc, ensure_ascii=False).encode('utf-8'), 'application/json')
    if not ok2:
        return {'ok': False, 'msg': '上传元数据失败：' + err}
    return {'ok': True, 'local': len(local), 'cloud': len(merged),
            'msg': '已把标签/收藏/集合同步到云空间（本地 %d 条，云端合并后 %d 条）' % (len(local), len(merged))}


def cloud_meta_pull():
    cfg = _cloud_load()
    ok, msg = _cloud_guard(cfg)
    if not ok:
        return {'ok': False, 'msg': msg}
    raw = _cloud_get_bytes(cfg, 'assetdock/%s/meta.json' % _cloud_space(cfg))
    if not raw:
        return {'ok': False, 'msg': '云空间里还没有元数据备份'}
    try:
        items = (json.loads(raw.decode('utf-8')) or {}).get('items') or []
    except Exception:
        return {'ok': False, 'msg': '云端元数据格式损坏'}
    con = connect()
    r = _meta_apply(con, items)
    con.commit()
    con.close()
    bump_data()
    return {'ok': True, 'msg': '已从云空间合并元数据：匹配 %d 条，新增标签 %d、收藏 %d、集合 %d' % (
        r['matched'], r['tags'], r['fav'], r['collections']), 'result': r}


def cloud_guide(save=False):
    out = {'ok': True, 'text': CLOUD_GUIDE, 'path': ''}
    if save:
        try:
            os.makedirs(EXPORT_DIR, exist_ok=True)
            p = os.path.join(EXPORT_DIR, '素材坞云空间_接入说明.txt')
            with open(p, 'w', encoding='utf-8') as f:
                f.write(CLOUD_GUIDE)
            out['path'] = p
        except Exception as e:
            out['path'] = ''
            out['msg'] = str(e)[:100]
    return out


# ================= v2.2.5 一键整理 / 清理 / 迁移 =================
TIDY_JOB = {'running': False, 'phase': 'idle', 'progress': 0, 'msg': '', 'result': None, 'error': '', 'ts': 0}
TIDY_MIGRATE = {'running': False, 'phase': 'idle', 'done': 0, 'total': 0, 'moved': 0, 'failed': 0,
                'bytes': 0, 'msg': '', 'error': '', 'batch': '', 't0': 0, 'dest': ''}
TIDY_LOCK = threading.Lock()
_TIDY_BROKEN = {'ids': None}
JUNK_DIRS = [os.path.join(os.path.splitdrive(BASE)[0] + os.sep, 'tmp_watch_probe')]


def _tidy_ensure_schema():
    try:
        con = connect()
        con.execute('CREATE TABLE IF NOT EXISTS migrate_log('
                    'id INTEGER PRIMARY KEY AUTOINCREMENT, batch TEXT, item_id INTEGER, '
                    'old_path TEXT, new_path TEXT, ts INTEGER)')
        con.execute('CREATE INDEX IF NOT EXISTS idx_migrate_log ON migrate_log(batch)')
        con.commit()
        con.close()
    except Exception:
        pass


def _tidy_scan_work():
    res = {'ts': 0, 'trash': {}, 'thumbs': {}, 'broken': {}, 'dupes': {}, 'junk': {'dirs': []}}
    try:
        TIDY_JOB.update(phase='scan', progress=5, msg='检查待删除箱…', error='')
        con = connect()
        now = time.time()
        rows = con.execute('SELECT id, trash_path, size, deleted_at, expire_at FROM trash').fetchall()
        listed = set(os.path.normcase(os.path.normpath(r[1])) for r in rows if r[1])
        exp = [r for r in rows if (r[4] or 0) <= now]
        trash_files = 0
        trash_dir_bytes = 0
        orphan_files = 0
        orphan_bytes = 0
        if os.path.isdir(TRASH_DIR):
            for root, _, files in os.walk(TRASH_DIR):
                for f in files:
                    p = os.path.join(root, f)
                    try:
                        sz = os.path.getsize(p)
                    except OSError:
                        continue
                    trash_files += 1
                    trash_dir_bytes += sz
                    if os.path.normcase(os.path.normpath(p)) not in listed:
                        orphan_files += 1
                        orphan_bytes += sz
        res['trash'] = {'count': len(rows), 'bytes': sum((r[2] or 0) for r in rows),
                        'expired': len(exp), 'expired_bytes': sum((r[2] or 0) for r in exp),
                        'dir_files': trash_files, 'dir_bytes': trash_dir_bytes,
                        'orphan_files': orphan_files, 'orphan_bytes': orphan_bytes}
        TIDY_JOB.update(progress=20, msg='检查缩略图缓存…')
        idm = {}
        for iid, mt in con.execute('SELECT id, mtime FROM items').fetchall():
            idm[iid] = mt or 0
        tot = 0
        tbytes = 0
        orph = 0
        obytes = 0
        if os.path.isdir(THUMB_DIR):
            for root, _, files in os.walk(THUMB_DIR):
                for f in files:
                    tot += 1
                    p = os.path.join(root, f)
                    try:
                        sz = os.path.getsize(p)
                    except OSError:
                        sz = 0
                    tbytes += sz
                    m = re.match(r'^(\d+)_(\d+)\.(webp|jpg|jpeg|png)$', f)
                    if not m or int(m.group(1)) not in idm or idm[int(m.group(1))] != int(m.group(2)):
                        orph += 1
                        obytes += sz
        res['thumbs'] = {'total': tot, 'bytes': tbytes, 'orphan': orph, 'orphan_bytes': obytes}
        TIDY_JOB.update(progress=35, msg='核对索引里的文件…')
        rows = con.execute('SELECT id, path, size FROM items').fetchall()
        broken = []
        bbytes = 0
        n = len(rows)
        for k, (iid, path, size) in enumerate(rows):
            if k % 2000 == 0:
                TIDY_JOB['progress'] = 35 + int(35 * k / max(1, n))
            try:
                if not path or not os.path.exists(path):
                    broken.append(iid)
                    bbytes += (size or 0)
            except OSError:
                broken.append(iid)
                bbytes += (size or 0)
        _TIDY_BROKEN['ids'] = broken
        res['broken'] = {'count': len(broken), 'bytes': bbytes}
        TIDY_JOB.update(progress=75, msg='统计完全重复文件…')
        plan = dup_exact_plan()
        res['dupes'] = {'groups': plan.get('groups', 0), 'ids': len(plan.get('ids') or []),
                        'bytes': plan.get('bytes', 0)}
        for jd in JUNK_DIRS:
            if os.path.isdir(jd):
                fc = 0
                jb = 0
                for root, _, files in os.walk(jd):
                    for f in files:
                        fc += 1
                        try:
                            jb += os.path.getsize(os.path.join(root, f))
                        except OSError:
                            pass
                res['junk']['dirs'].append({'path': jd, 'files': fc, 'bytes': jb})
        con.close()
        res['ts'] = int(time.time())
        TIDY_JOB.update(running=False, phase='ready', progress=100, msg='扫描完成', result=res, ts=res['ts'])
        TIDY_MIGRATE['msg'] = TIDY_MIGRATE.get('msg') or ''
    except Exception as e:
        TIDY_JOB.update(running=False, phase='error', error=str(e)[:200], msg='扫描失败：' + str(e)[:120])
    finally:
        TIDY_JOB['running'] = False
        TIDY_JOB['progress'] = 100


def start_tidy_scan(force=False):
    if TIDY_JOB.get('running'):
        return False
    if not force and TIDY_JOB.get('result') and time.time() - (TIDY_JOB.get('ts') or 0) < 600:
        return False
    TIDY_JOB.update(running=True, phase='scan', progress=2, msg='开始体检…', error='')
    threading.Thread(target=_tidy_scan_work, daemon=True).start()
    return True


def tidy_clean(actions):
    actions = set(actions or [])
    if not actions:
        return {'ok': False, 'msg': '没有选择要清理的项目'}
    out = {'ok': True, 'freed': 0, 'actions': {}, 'msg': ''}
    try:
        _tidy_ensure_schema()
        con = connect()
        now = time.time()
        if 'trash' in actions:
            rows = con.execute('SELECT id, trash_path, expire_at, size FROM trash').fetchall()
            listed = set(os.path.normcase(os.path.normpath(r[1])) for r in rows if r[1])
            removed = 0
            freed = 0
            for tid, tp, expire, size in rows:
                if (expire or 0) <= now and tp and os.path.exists(tp):
                    try:
                        sz = os.path.getsize(tp)
                        os.remove(tp)
                        removed += 1
                        freed += sz
                    except OSError:
                        pass
            con.execute('DELETE FROM trash WHERE expire_at <= ?', (int(now),))
            orph = 0
            if os.path.isdir(TRASH_DIR):
                for root, _, files in os.walk(TRASH_DIR):
                    for f in files:
                        p = os.path.join(root, f)
                        if os.path.normcase(os.path.normpath(p)) not in listed:
                            try:
                                sz = os.path.getsize(p)
                                os.remove(p)
                                orph += 1
                                freed += sz
                            except OSError:
                                pass
                for root, dirs, files in os.walk(TRASH_DIR, topdown=False):
                    if os.path.normcase(root) != os.path.normcase(TRASH_DIR) and not os.listdir(root):
                        try:
                            os.rmdir(root)
                        except OSError:
                            pass
            out['actions']['trash'] = {'expired_removed': removed, 'orphan_removed': orph, 'freed': freed}
            out['freed'] += freed
        if 'thumbs' in actions:
            idm = {}
            for iid, mt in con.execute('SELECT id, mtime FROM items').fetchall():
                idm[iid] = mt or 0
            removed = 0
            freed = 0
            if os.path.isdir(THUMB_DIR):
                for root, _, files in os.walk(THUMB_DIR):
                    for f in files:
                        m = re.match(r'^(\d+)_(\d+)\.(webp|jpg|jpeg|png)$', f)
                        if not m:
                            continue
                        iid = int(m.group(1))
                        if iid in idm and idm[iid] == int(m.group(2)):
                            continue
                        p = os.path.join(root, f)
                        try:
                            sz = os.path.getsize(p)
                            os.remove(p)
                            removed += 1
                            freed += sz
                        except OSError:
                            pass
            out['actions']['thumbs'] = {'removed': removed, 'freed': freed}
            out['freed'] += freed
        if 'broken' in actions:
            ids = _TIDY_BROKEN.get('ids')
            if ids is None:
                rows = con.execute('SELECT id, path FROM items').fetchall()
                ids = [iid for iid, path in rows if not path or not os.path.exists(path)]
            removed = 0
            for i in range(0, len(ids), 400):
                chunk = ids[i:i + 400]
                ph = ','.join('?' * len(chunk))
                con.execute('DELETE FROM items WHERE id IN (%s)' % ph, chunk)
                con.execute('DELETE FROM item_tags WHERE item_id IN (%s)' % ph, chunk)
                con.execute('DELETE FROM fav WHERE item_id IN (%s)' % ph, chunk)
                con.execute('DELETE FROM collection_items WHERE item_id IN (%s)' % ph, chunk)
                removed += len(chunk)
            _TIDY_BROKEN['ids'] = []
            out['actions']['broken'] = {'removed': removed}
        if 'dupes' in actions:
            plan = dup_exact_plan()
            batch = 'tidy_' + time.strftime('%Y%m%d_%H%M%S', time.localtime(now)) + '_' + uuid.uuid4().hex[:6]
            moved = 0
            freed = 0
            for iid in (plan.get('ids') or []):
                r = trash_one(con, iid, batch, now)
                if r.get('ok'):
                    moved += 1
                    freed += r.get('size') or 0
            out['actions']['dupes'] = {'moved': moved, 'freed': freed, 'batch': batch}
            out['freed'] += freed
        if 'junk' in actions:
            removed_dirs = []
            freed = 0
            for jd in JUNK_DIRS:
                if not os.path.isdir(jd):
                    continue
                for root, _, files in os.walk(jd):
                    for f in files:
                        try:
                            freed += os.path.getsize(os.path.join(root, f))
                        except OSError:
                            pass
                try:
                    shutil.rmtree(jd, ignore_errors=True)
                    removed_dirs.append(jd)
                except Exception:
                    pass
                con.execute('DELETE FROM items WHERE path LIKE ?', (jd + os.sep + '%',))
            out['actions']['junk'] = {'removed': removed_dirs, 'freed': freed}
            out['freed'] += freed
        con.commit()
        con.close()
        bump_data()
        TIDY_JOB['result'] = None
        TIDY_JOB['ts'] = 0
        out['msg'] = '清理完成，释放 %.1f MB' % (out['freed'] / 1048576.0)
    except Exception as e:
        out = {'ok': False, 'msg': '清理失败：' + str(e)[:160]}
    return out


def _tidy_scope_rows(d):
    scope = (d.get('scope') or 'all').strip()
    value = (d.get('value') or '').strip()
    con = connect()
    try:
        if scope == 'ids':
            _iv = d.get('ids')
            ids = [int(x) for x in _iv] if isinstance(_iv, list) else parse_ids(_iv or '', 5000)
            if not ids:
                return []
            ph = ','.join('?' * len(ids))
            return con.execute('SELECT id, path, name, ext, media, size FROM items WHERE id IN (%s)' % ph,
                               ids).fetchall()
        if scope == 'disk':
            if not value:
                return []
            return con.execute('SELECT id, path, name, ext, media, size FROM items WHERE path LIKE ?',
                               (value.rstrip(':\\/') + ':\\%',)).fetchall()
        if scope == 'fav':
            return con.execute('SELECT i.id, i.path, i.name, i.ext, i.media, i.size FROM items i JOIN fav f ON f.item_id=i.id').fetchall()
        if scope == 'cat':
            if not value:
                return []
            return con.execute('SELECT id, path, name, ext, media, size FROM items WHERE cat=?', (value,)).fetchall()
        return con.execute('SELECT id, path, name, ext, media, size FROM items').fetchall()
    finally:
        con.close()


def _tidy_target_path(dest, path, flatten, cat):
    if flatten:
        return os.path.join(dest, _safe_seg(cat or '其他'), os.path.basename(path))
    drive, rest = os.path.splitdrive(path)
    d = re.sub(r'[^A-Za-z0-9]', '', drive) or 'disk'
    return os.path.join(dest, d, rest.lstrip('\\/'))


def tidy_migrate_plan(d):
    dest = (d.get('dest') or '').strip().strip('"')
    if not dest or not os.path.isabs(dest):
        return {'ok': False, 'msg': '目标目录要填完整路径，例如 E:\\素材库'}
    rows = _tidy_scope_rows(d)
    flatten = bool(d.get('flatten'))
    dnc = os.path.normcase(os.path.normpath(dest))
    todo = []
    total_bytes = 0
    for iid, path, name, ext, media, size in rows:
        if not path:
            continue
        if os.path.normcase(os.path.normpath(path)).startswith(dnc + os.sep):
            continue
        todo.append((iid, path, name, ext, media, size))
        total_bytes += size or 0
    sample = []
    for iid, path, name, ext, media, size in todo[:12]:
        sample.append({'name': name, 'from': path,
                       'to': _tidy_target_path(dest, path, flatten, '')})
    return {'ok': True, 'count': len(todo), 'bytes': total_bytes, 'sample': sample, 'dest': dest}


def tidy_migrate_start(d):
    dest = (d.get('dest') or '').strip().strip('"')
    if not dest or not os.path.isabs(dest):
        return {'ok': False, 'msg': '目标目录要填完整路径，例如 E:\\素材库'}
    if TIDY_MIGRATE.get('running'):
        return {'ok': False, 'msg': '上一次迁移还在进行中'}
    rows = _tidy_scope_rows(d)
    flatten = bool(d.get('flatten'))
    dnc = os.path.normcase(os.path.normpath(dest))
    todo = [r for r in rows if r[1] and not os.path.normcase(os.path.normpath(r[1])).startswith(dnc + os.sep)]
    if not todo:
        return {'ok': False, 'msg': '范围内没有可迁移的文件（可能都已经在目标目录里）'}
    try:
        os.makedirs(dest, exist_ok=True)
    except OSError as e:
        return {'ok': False, 'msg': '无法创建目标目录：' + str(e)[:80]}
    _tidy_ensure_schema()
    batch = time.strftime('%Y%m%d_%H%M%S', time.localtime()) + '_' + uuid.uuid4().hex[:6]
    TIDY_MIGRATE.update(running=True, phase='migrating', done=0, total=len(todo), moved=0, failed=0,
                        bytes=0, msg='准备迁移…', error='', batch=batch, t0=time.time(), dest=dest)
    threading.Thread(target=_tidy_migrate_worker,
                     args=(None, [tuple(r) for r in todo], dest, flatten, batch), daemon=True).start()
    return {'ok': True, 'msg': '开始迁移 %d 项' % len(todo), 'job': dict(TIDY_MIGRATE)}



def _tidy_migrate_worker(_unused, rows, dest, flatten, batch):
    total = len(rows)
    con = connect()
    manifest = []
    try:
        for n, (iid, path, name, ext, media, size) in enumerate(rows, 1):
            TIDY_MIGRATE['msg'] = '(%d/%d) %s' % (n, total, name or '')
            try:
                if not os.path.exists(path):
                    TIDY_MIGRATE['failed'] += 1
                    continue
                target = _tidy_target_path(dest, path, flatten, guess_cat(path, media))
                os.makedirs(os.path.dirname(target), exist_ok=True)
                if os.path.exists(target):
                    target = _unique_target(os.path.dirname(target), os.path.basename(target))
                sz = os.path.getsize(path)
                shutil.move(path, target)
                st = os.stat(target)
                media2 = media_of(os.path.splitext(target)[1])
                con.execute('UPDATE items SET path=?,name=?,size=?,mtime=?,loc=?,cat=?,sub=? WHERE id=?',
                            (target, os.path.basename(target), st.st_size, int(st.st_mtime), location_of(target),
                             guess_cat(target, media2), sub_of(target, media2), iid))
                con.execute('INSERT INTO migrate_log(batch,item_id,old_path,new_path,ts) VALUES(?,?,?,?,?)',
                            (batch, iid, path, target, int(time.time())))
                manifest.append({'id': iid, 'old': path, 'new': target, 'bytes': sz})
                TIDY_MIGRATE['moved'] += 1
                TIDY_MIGRATE['bytes'] += sz
                if n % 200 == 0:
                    con.commit()
            except Exception:
                TIDY_MIGRATE['failed'] += 1
            finally:
                TIDY_MIGRATE['done'] = n
        con.commit()
        try:
            os.makedirs(EXPORT_DIR, exist_ok=True)
            mf = os.path.join(EXPORT_DIR, '迁移清单_%s.json' % batch)
            with open(mf, 'w', encoding='utf-8') as f:
                json.dump({'batch': batch, 'dest': dest, 'ts': int(time.time()), 'files': manifest}, f,
                          ensure_ascii=False, indent=1)
            TIDY_MIGRATE['manifest'] = mf
        except Exception:
            pass
        bump_data()
        TIDY_MIGRATE['phase'] = 'done'
        TIDY_MIGRATE['msg'] = '迁移完成：%d 项，%.1f MB，失败 %d' % (
            TIDY_MIGRATE['moved'], TIDY_MIGRATE['bytes'] / 1048576.0, TIDY_MIGRATE['failed'])
        TIDY_JOB['result'] = None
        TIDY_JOB['ts'] = 0
    except Exception as e:
        TIDY_MIGRATE['phase'] = 'error'
        TIDY_MIGRATE['error'] = str(e)[:160]
        TIDY_MIGRATE['msg'] = '迁移失败：' + str(e)[:100]
    finally:
        con.close()
        TIDY_MIGRATE['running'] = False


def tidy_migrate_undo():
    _tidy_ensure_schema()
    con = connect()
    b = con.execute('SELECT batch FROM migrate_log ORDER BY id DESC LIMIT 1').fetchone()
    if not b:
        con.close()
        return {'ok': False, 'msg': '没有可撤销的迁移记录'}
    batch = b[0]
    rows = con.execute('SELECT item_id, old_path, new_path FROM migrate_log WHERE batch=?', (batch,)).fetchall()
    back = 0
    failed = 0
    for iid, old_path, new_path in rows:
        try:
            if not new_path or not os.path.exists(new_path):
                failed += 1
                continue
            os.makedirs(os.path.dirname(old_path), exist_ok=True)
            target = old_path if not os.path.exists(old_path) else _unique_target(os.path.dirname(old_path),
                                                                                  os.path.basename(old_path))
            shutil.move(new_path, target)
            st = os.stat(target)
            media = media_of(os.path.splitext(target)[1])
            con.execute('UPDATE items SET path=?,name=?,size=?,mtime=?,loc=?,cat=?,sub=? WHERE id=?',
                        (target, os.path.basename(target), st.st_size, int(st.st_mtime), location_of(target),
                         guess_cat(target, media), sub_of(target, media), iid))
            con.execute('DELETE FROM migrate_log WHERE batch=? AND item_id=?', (batch, iid))
            back += 1
        except Exception:
            failed += 1
    con.commit()
    con.close()
    bump_data()
    return {'ok': True, 'restored': back, 'failed': failed,
            'msg': '已撤销迁移：移回 %d 项，失败 %d' % (back, failed)}


class Handler(BaseHTTPRequestHandler):
    server_version = 'MediaLib'


    def log_message(self, fmt, *args):
        pass

    def _send(self, code, body=b'', ctype='application/json; charset=utf-8', extra=None):
        if isinstance(body, str):
            body = body.encode('utf-8')
        self.send_response(code)
        self.send_header('Content-Type', ctype)
        self.send_header('Content-Length', str(len(body)))
        self.send_header('Cache-Control', 'no-store')
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        if self.command != 'HEAD':
            self.wfile.write(body)

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj, ensure_ascii=False), 'application/json; charset=utf-8')

    def do_GET(self):
        if not hasattr(self, '_json_body'):
            self._json_body = {}
        u = urlparse(self.path)
        q = parse_qs(u.query)
        p = u.path

        if p == '/' or p == '/index.html':
            try:
                with open(app_html_file(), 'r', encoding='utf-8') as f:
                    self._send(200, f.read(), 'text/html; charset=utf-8')
            except FileNotFoundError:
                self._send(500, 'app.html 缺失', 'text/plain; charset=utf-8')
            return

        if p == '/loading':
            self._send(200, LOADING_HTML, 'text/html; charset=utf-8')
            return

        if p == '/api/progress':
            self._json(get_progress())
            return

        if p == '/api/update':
            self._json(check_update(force=(q.get('force') or ['0'])[0] == '1'))
            return
        if p == '/api/update/install':
            self._json(update_install())
            return
        if p == '/api/update/progress':
            self._json(update_progress())
            return
        if p == '/api/watch':
            self._json(watch_status())
            return

        # v2.2.5 云空间
        if p == '/api/cloud/status':
            self._json(cloud_status()); return
        if p == '/api/cloud/setup':
            d = self._json_body or {}
            env_id = d.get('envId') if d.get('envId') is not None else (q.get('envId') or [''])[0]
            api_key = d.get('apiKey') if d.get('apiKey') is not None else (q.get('apiKey') or [''])[0]
            r = cloud_setup(env_id, api_key)
            self._json(r, 200 if r.get('ok') else 400); return
        if p == '/api/cloud/library':
            self._json(cloud_library()); return
        if p == '/api/cloud/upload':
            self._json(cloud_start_upload(self._json_body or {})); return
        if p == '/api/cloud/stop':
            CLOUD_JOB['cancel'] = True
            self._json({'ok': True, 'msg': '已请求停止'}); return
        if p == '/api/cloud/download':
            d = self._json_body or {}
            self._json(cloud_download(d.get('sha') or (q.get('sha') or [''])[0])); return
        if p == '/api/cloud/delete':
            d = self._json_body or {}
            self._json(cloud_delete(d.get('sha') or (q.get('sha') or [''])[0])); return
        if p == '/api/cloud/meta/push':
            self._json(cloud_meta_push()); return
        if p == '/api/cloud/meta/pull':
            self._json(cloud_meta_pull()); return
        if p == '/api/cloud/device':
            d = self._json_body or {}
            self._json(cloud_device_action(d.get('action') or (q.get('action') or [''])[0],
                                           d.get('id') or (q.get('id') or [''])[0])); return
        if p == '/api/cloud/guide':
            self._json(cloud_guide(save=(q.get('save') or ['0'])[0] == '1')); return
        # v2.2.5 一键整理 / 清理 / 迁移
        if p == '/api/tidy/scan':
            start_tidy_scan(force=(q.get('force') or ['0'])[0] == '1')
            self._json({'ok': True, 'job': dict(TIDY_JOB)}); return
        if p == '/api/tidy/status':
            self._json({'ok': True, 'job': dict(TIDY_JOB), 'migrate': dict(TIDY_MIGRATE)}); return
        if p == '/api/tidy/clean':
            _acts = (self._json_body or {}).get('actions')
            if _acts is None:
                _acts = [x for x in (q.get('actions') or [''])[0].split(',') if x]
            self._json(tidy_clean(_acts)); return
        if p == '/api/tidy/migrate/plan':
            self._json(tidy_migrate_plan(self._json_body or {})); return
        if p == '/api/tidy/migrate':
            r = tidy_migrate_start(self._json_body or {})
            self._json(r, 200 if r.get('ok') else 400); return
        if p == '/api/tidy/migrate/undo':
            self._json(tidy_migrate_undo()); return

        if p == '/api/facets':
            self.api_facets(q)
            return

        if p == '/api/items':
            self.api_items(q)
            return

        if p == '/api/similar':
            api_similar_image(self)
            return

        if p == '/api/feedback':
            api_feedback(self)
            return

        if p == '/api/albums':
            self.api_albums()
            return

        if p == '/api/collections':
            api_collections(self)
            return
        if p == '/api/collection/create':
            api_collection_create(self, (q.get('name') or [''])[0])
            return
        if p == '/api/collection/add':
            try:
                cid = int((q.get('cid') or ['0'])[0])
            except ValueError:
                cid = 0
            api_collection_add(self, (q.get('ids') or [''])[0], (q.get('name') or [''])[0], cid)
            return
        if p == '/api/collection/remove':
            try:
                cid = int((q.get('cid') or ['0'])[0])
            except ValueError:
                cid = 0
            api_collection_remove(self, (q.get('ids') or [''])[0], cid)
            return
        if p == '/api/collection/delete':
            try:
                cid = int((q.get('cid') or ['0'])[0])
            except ValueError:
                cid = 0
            api_collection_delete(self, cid)
            return
        if p == '/api/collection/export':
            try:
                cid = int((q.get('cid') or ['0'])[0])
            except ValueError:
                cid = 0
            api_collection_export(self, cid, (q.get('dest') or [''])[0],
                                  (q.get('pattern') or ['{n}_{name}'])[0],
                                  (q.get('keep_tree') or ['0'])[0] == '1',
                                  (q.get('flatten') or ['0'])[0] == '1')
            return

        if p == '/api/contactsheet':
            api_contact_sheet(self, (q.get('ids') or [''])[0],
                              (q.get('cols') or ['6'])[0], (q.get('thumb') or ['240'])[0],
                              (q.get('dest') or [''])[0], (q.get('pdf') or ['1'])[0] == '1')
            return

        if p == '/api/meta/export':
            api_meta_export(self)
            return
        if p == '/api/meta/merge':
            api_meta_merge(self)
            return

        if p == '/api/semantic/start':
            ok = start_semantic_scan()
            self._json({'ok': ok, 'job': SEMANTIC_JOB, 'pending': semantic_pending()})
            return
        if p == '/api/semantic/status':
            self._json({'ok': True, 'job': SEMANTIC_JOB, 'pending': semantic_pending(),
                        'vision': vision_available(), 'vision_msg': _VISION.get('msg', '')})
            return
        if p == '/api/semantic/stop':
            SEMANTIC_JOB['stop'] = True
            self._json({'ok': True})
            return

        m = re.match(r'^/thumb/(\d+)$', p)
        if m:
            self.serve_thumb(int(m.group(1)))
            return

        m = re.match(r'^/api/item/(\d+)$', p)
        if m:
            self.api_item(int(m.group(1)))
            return

        m = re.match(r'^/preview/(\d+)$', p)
        if m:
            self.serve_preview(int(m.group(1)))
            return

        m = re.match(r'^/docpage/(\d+)$', p)
        if m:
            self.serve_docpage(int(m.group(1)), q)
            return

        m = re.match(r'^/file/(\d+)$', p)
        if m:
            self.serve_file(int(m.group(1)))
            return

        m = re.match(r'^/play/(\d+)$', p)
        if m:
            self.serve_play(int(m.group(1)))
            return

        m = re.match(r'^/api/mpvplay/(\d+)$', p)
        if m:
            self.api_mpvplay(int(m.group(1)))
            return

        m = re.match(r'^/api/playprep/(\d+)$', p)
        if m:
            self.api_playprep(int(m.group(1)), q)
            return

        m = re.match(r'^/api/open/(\d+)$', p)
        if m:
            self.api_open(int(m.group(1)), 'open')
            return

        m = re.match(r'^/api/reveal/(\d+)$', p)
        if m:
            self.api_open(int(m.group(1)), 'reveal')
            return

        if p == '/api/batchdelete':
            api_batch_delete(self, (q.get('ids') or [''])[0])
            return

        m = re.match(r'^/api/delete/(\d+)$', p)
        if m:
            api_delete(self, int(m.group(1)))
            return

        m = re.match(r'^/api/rename/(\d+)$', p)
        if m:
            api_rename(self, int(m.group(1)), (q.get('name') or [''])[0])
            return

        m = re.match(r'^/api/copyclip/(\d+)$', p)
        if m:
            api_clip(self, int(m.group(1)), False)
            return

        m = re.match(r'^/api/cutclip/(\d+)$', p)
        if m:
            api_clip(self, int(m.group(1)), True)
            return

        if p == '/api/trash':
            api_trash_list(self); return
        if p == '/api/trash/add':
            api_trash_add(self, (q.get('ids') or [''])[0]); return
        if p == '/api/trash/restore':
            api_trash_restore(self, (q.get('ids') or [''])[0]); return
        if p == '/api/trash/undo':
            api_trash_undo(self); return
        if p == '/api/trash/clear':
            api_trash_clear(self); return

        if p == '/api/tags':
            api_tags(self); return
        if p == '/api/tag/add':
            api_tag_add(self, (q.get('ids') or [''])[0], (q.get('name') or [''])[0]); return
        if p == '/api/tag/remove':
            api_tag_remove(self, (q.get('ids') or [''])[0], (q.get('name') or [''])[0]); return
        if p == '/api/tag/delete':
            api_tag_delete(self, (q.get('name') or [''])[0]); return
        if p == '/api/fav':
            api_fav(self, (q.get('ids') or [''])[0], (q.get('on') or ['0'])[0] == '1'); return
        m = re.match(r'^/api/itemtags/(\d+)$', p)
        if m:
            api_item_tags(self, int(m.group(1))); return

        if p == '/api/dedupe/start':
            ok = start_dedupe()
            self._json({'ok': ok, 'msg': '已开始分析' if ok else '正在分析中'}); return
        if p == '/api/dedupe/status':
            g = dup_groups() if not DEDUPE_JOB.get('running') and DEDUPE_JOB.get('phase') in ('ready', 'idle') else None
            self._json({'job': DEDUPE_JOB, 'exact_count': (g or {}).get('exact_count', 0),
                        'similar_count': (g or {}).get('similar_count', 0)}); return
        if p == '/api/dedupe/plan':
            self._json(dup_exact_plan()); return
        if p == '/api/dedupe/groups':
            g = dup_groups()
            g['job'] = DEDUPE_JOB
            self._json(g); return

        if p == '/api/content/start':
            ok = start_content((q.get('scope') or ['smart'])[0])
            self._json({'ok': ok, 'job': CONTENT_JOB, 'ocr': ocr_available()}); return
        if p == '/api/faces/start':
            ok = start_face_scan((q.get('mode') or [''])[0] == 'clean')
            self._json({'ok': ok, 'job': FACE_JOB}); return
        if p == '/api/faces/status':
            self._json(FACE_JOB); return
        if p == '/api/open_external':
            path = (q.get('path') or [''])[0]
            win = GUI_CTX.get('win')
            if not path or not win:
                self._json({'ok': False, 'msg': '窗口未就绪'}, 503); return
            try:
                name = os.path.basename(path)
                win.load_url(GUI_CTX.get('url', '') + '?q=' + quote(name))
                win.show()
                win.restore()
                self._json({'ok': True}); return
            except Exception as e:
                self._json({'ok': False, 'msg': str(e)[:120]}, 500); return
        if p == '/api/content/stop':
            CONTENT_JOB['stop'] = True
            self._json({'ok': True}); return
        if p == '/api/content/status':
            con = connect()
            indexed = con.execute('SELECT COUNT(*) FROM items WHERE content<>""').fetchone()[0]
            pending = con.execute('SELECT COUNT(*) FROM items WHERE media="文档" AND (content_state=0 OR content_mtime<mtime)').fetchone()[0]
            pending_img = con.execute('SELECT COUNT(*) FROM items WHERE media="图片" AND (content_state<>2 OR vision_state<>2)').fetchone()[0]
            con.close()
            self._json({'job': CONTENT_JOB, 'indexed': indexed, 'pending_docs': pending,
                        'pending_images': pending_img, 'vision': vision_available(),
                        'vision_msg': _VISION.get('msg', ''), 'ocr': ocr_available()}); return

        if p == '/api/batchrename/plan':
            api_batchrename_plan(self, (q.get('ids') or [''])[0], (q.get('pattern') or [''])[0],
                                 (q.get('start') or ['1'])[0], (q.get('dest') or [''])[0],
                                 (q.get('mode') or ['rename'])[0], (q.get('keep_tree') or ['0'])[0] == '1')
            return
        if p == '/api/batchrename':
            api_batch_rename(self, (q.get('ids') or [''])[0], (q.get('pattern') or [''])[0],
                             (q.get('start') or ['1'])[0]); return
        if p == '/api/batcharchive':
            api_batch_archive(self, (q.get('ids') or [''])[0], (q.get('dest') or [''])[0],
                              (q.get('pattern') or ['{n}_{name}'])[0],
                              (q.get('keep_tree') or ['0'])[0] == '1'); return
        if p == '/api/batchundo':
            api_batch_undo(self); return
        if p == '/api/batchmove':
            api_batch_move(self, (q.get('ids') or [''])[0], (q.get('dest') or [''])[0],
                           (q.get('mkdir') or ['0'])[0] == '1'); return
        if p == '/api/batchconvert':
            api_batch_convert(self, (q.get('ids') or [''])[0], (q.get('fmt') or ['webp'])[0],
                              (q.get('quality') or ['85'])[0], (q.get('dest') or [''])[0]); return

        if p == '/api/convert/start':
            self.api_convert_start(); return
        if p == '/api/convert/status':
            self._json({'ok': True, 'job': convert_status()}); return

        m = re.match(r'^/api/wm/preview/(\d+)$', p)
        if m:
            self.api_wm_preview(int(m.group(1))); return
        if p == '/api/watermark/remove':
            self.api_watermark_remove(); return
        if p == '/api/watermark/auto':
            self.api_watermark_auto(); return

        # v2.0：外部资源搜索已下线，只保留本地索引与本地内容搜索。

        self._send(404, 'not found', 'text/plain; charset=utf-8')

    def do_HEAD(self):
        self.do_GET()

    def do_POST(self):
        # 打开/定位这类动作走 POST，复用 GET 的分发；转换/去水印需要读 JSON 请求体
        self._json_body = {}
        try:
            n = int(self.headers.get('Content-Length') or 0)
            if 0 < n <= 48 * 1024 * 1024:
                raw = self.rfile.read(n)
                if raw:
                    self._json_body = json.loads(raw.decode('utf-8'))
        except Exception:
            self._json_body = {}
        self.do_GET()

    def api_convert_start(self):
        d = self._json_body or {}
        ok, msg = start_convert(d.get('ids') or [], d.get('target') or 'pdf',
                                d.get('dpi') or 200, d.get('dest') or '')
        self._json({'ok': ok, 'msg': msg, 'job': convert_status()})

    def api_wm_preview(self, item_id):
        con = connect()
        row = con.execute('SELECT path, ext, media FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row or row[2] != '图片' or not os.path.exists(row[0]):
            self._send(404, '这张图片已不在原位', 'text/plain; charset=utf-8')
            return
        try:
            from PIL import Image, ImageOps
            with Image.open(row[0]) as im:
                im = ImageOps.exif_transpose(im)
                im.thumbnail((2400, 2400), Image.LANCZOS)
                if im.mode not in ('RGB', 'RGBA'):
                    im = im.convert('RGBA' if 'A' in im.getbands() else 'RGB')
                buf = io.BytesIO()
                im.save(buf, 'PNG', optimize=True)
            self._send(200, buf.getvalue(), 'image/png')
        except Exception as e:
            self._send(404, '这个图片格式解不出来，暂时不能去水印：' + str(e)[:80],
                       'text/plain; charset=utf-8')

    def api_watermark_remove(self):
        d = self._json_body or {}
        try:
            item_id = int(d.get('id') or 0)
        except (TypeError, ValueError):
            item_id = 0
        mask_s = d.get('mask') or ''
        if not item_id or not mask_s:
            self._json({'ok': False, 'msg': '缺少图片或涂抹遮罩'}, 400)
            return
        con = connect()
        row = con.execute('SELECT path, name, ext, media FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row or row[3] != '图片' or not os.path.exists(row[0]):
            self._json({'ok': False, 'msg': '这张图片已不在原位'}, 404)
            return
        path, name, ext, media = row
        try:
            target = watermark_remove_file(path, name, mask_s, d.get('radius') or 4)
            _index_output(target, '图片')
            bump_data()
            self._json({'ok': True, 'path': target, 'name': os.path.basename(target),
                        'id': self._lookup_id(target), 'msg': '已生成去水印副本'})
        except Exception as e:
            self._json({'ok': False, 'msg': '去水印失败：' + str(e)[:180]}, 500)

    def api_watermark_auto(self):
        d = self._json_body or {}
        try:
            item_id = int(d.get('id') or 0)
        except (TypeError, ValueError):
            item_id = 0
        if not item_id:
            self._json({'ok': False, 'msg': '缺少图片'}, 400)
            return
        con = connect()
        row = con.execute('SELECT path, name, ext, media FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row or row[3] != '图片' or not os.path.exists(row[0]):
            self._json({'ok': False, 'msg': '这张图片已不在原位'}, 404)
            return
        try:
            target, pixels, boxes = watermark_auto_file(row[0], row[1],
                                                        d.get('strength') or 3, d.get('radius') or 5)
            _index_output(target, '图片')
            bump_data()
            self._json({'ok': True, 'path': target, 'name': os.path.basename(target),
                        'id': self._lookup_id(target), 'pixels': pixels, 'regions': boxes,
                        'msg': '已自动识别 %d 处水印区域并生成副本' % max(1, boxes)})
        except Exception as e:
            self._json({'ok': False, 'msg': '一键去水印失败：' + str(e)[:180]}, 500)

    def api_discover_search(self, q):
        try:
            r = discover_search((q.get('q') or [''])[0], (q.get('kinds') or [''])[0],
                                (q.get('sources') or [''])[0], (q.get('limit') or ['16'])[0])
            self._json(r)
        except Exception as e:
            self._json({'ok': False, 'msg': '搜索失败：' + str(e)[:180], 'items': [], 'status': []}, 500)

    def api_index_add(self):
        d = self._json_body or {}
        r = index_add_source(d.get('url') or '', d.get('name') or '')
        self._json(r, 200 if r.get('ok') else 400)

    def api_index_remove(self):
        d = self._json_body or {}
        r = index_remove_source(d.get('id') or 0)
        self._json(r, 200 if r.get('ok') else 400)

    def api_index_crawl(self):
        d = self._json_body or {}
        ok, msg = start_index_crawl(d.get('id') or 0)
        self._json({'ok': ok, 'msg': msg, 'job': index_status()}, 200 if ok else 409)

    def api_discover_site(self):
        d = self._json_body or {}
        try:
            r = discover_site(d.get('url') or '', d.get('q') or '', d.get('kinds') or '',
                              d.get('max_pages') or 5, d.get('max_items') or 80)
            self._json(r)
        except Exception as e:
            self._json({'ok': False, 'msg': '嗅探失败：' + str(e)[:180], 'items': []}, 500)

    def api_discover_download(self):
        d = self._json_body or {}
        if not (d.get('url') or '').strip():
            self._json({'ok': False, 'msg': '缺少资源地址'}, 400)
            return
        meta = {'url': d.get('url'), 'name': d.get('name') or '', 'kind': d.get('kind') or '图片',
                'source': d.get('source') or '', 'license': d.get('license') or '',
                'page': d.get('page') or '', 'title': d.get('title') or ''}
        ok, msg = start_discover_download(meta)
        self._json({'ok': ok, 'msg': msg, 'token': msg if ok else ''}, 200 if ok else 409)

    def api_discover_ingest(self):
        d = self._json_body or {}
        r = discover_ingest(d.get('token') or '')
        self._json(r, 200 if r.get('ok') else 400)

    def api_discover_thumb(self, q):
        url = (q.get('url') or [''])[0]
        try:
            p = discover_thumb_path(url)
            with open(p, 'rb') as f:
                data = f.read()
            self._send(200, data, 'image/png', {'X-Content-Type-Options': 'nosniff'})
        except Exception as e:
            self._send(404, str(e)[:180], 'text/plain; charset=utf-8')

    def _lookup_id(self, path):
        try:
            con = connect()
            r = con.execute('SELECT id FROM items WHERE path=?', (path,)).fetchone()
            con.close()
            return r[0] if r else 0
        except Exception:
            return 0

    def api_facets(self, q=None):
        def gv(k, d=''):
            return ((q or {}).get(k) or [d])[0]

        p = {'type': gv('type', '全部'), 'cat': gv('cat', '全部'), 'loc': gv('loc', '全部'),
             'sub': gv('sub', ''), 'q': gv('q', '').strip(), 'ext': gv('ext', ''), 'recent': gv('recent', ''),
             'disk': gv('disk', ''), 'tag': gv('tag', ''), 'fav': gv('fav', ''),
             'orient': gv('orient', ''), 'minw': gv('minw', ''), 'minh': gv('minh', ''),
             'alpha': gv('alpha', ''), 'durmin': gv('durmin', ''), 'durmax': gv('durmax', ''),
             'color': gv('color', ''), 'collection': gv('collection', ''), 'unuseddays': gv('unuseddays', '')}
        key = ('facets',) + tuple(sorted((k, str(v)) for k, v in p.items())) + (_DATA_VER,)
        cached = _STATS_CACHE.get(key)
        if cached is not None:
            self._json(cached)
            return

        con = connect()

        def query(sql, overrides=None, group=''):
            pp = dict(p)
            if overrides:
                pp.update(overrides)
            wsql, args = _filter(pp)
            return con.execute(sql + ' ' + wsql + (' ' + group if group else ''), args)

        total = query('SELECT COUNT(*) FROM items').fetchone()[0]
        media = dict(query('SELECT media, COUNT(*) FROM items',
                           {'type': '全部'}, 'GROUP BY media').fetchall())
        cats = query('SELECT cat, COUNT(*) c FROM items',
                     {'cat': '全部'}, 'GROUP BY cat').fetchall()
        locs = query('SELECT loc, COUNT(*) c FROM items',
                     {'loc': '全部'}, 'GROUP BY loc').fetchall()
        subs = query('SELECT cat, sub, COUNT(*) c FROM items',
                     {'sub': ''}, 'GROUP BY cat, sub').fetchall()
        disks = query('SELECT substr(path,1,2) d, COUNT(*) c FROM items',
                      {'disk': ''}, 'GROUP BY d').fetchall()
        favs = query('SELECT COUNT(*) FROM fav f JOIN items ON items.id=f.item_id',
                     {'fav': ''}).fetchone()[0]
        tags = query('SELECT t.name,COUNT(it.item_id) FROM tags t '
                     'JOIN item_tags it ON it.tag_id=t.id '
                     'JOIN items ON items.id=it.item_id',
                     {'tag': ''}, 'GROUP BY t.name').fetchall()
        color_rows = query('SELECT colors, COUNT(*) FROM items WHERE colors<>"" AND colors<>"-"',
                           {'color': ''}, 'GROUP BY colors').fetchall()
        color_counts = {}
        for cs, c in color_rows:
            for hx in (cs or '').split(','):
                if re.match(r'^#[0-9A-F]{6}$', hx):
                    color_counts[hx] = color_counts.get(hx, 0) + c
        con.close()
        data = {'total': total, 'media': media,
                'cats': sorted([{'k': k, 'n': n} for k, n in cats if k], key=lambda x: -x['n']),
                'locs': sorted([{'k': k, 'n': n} for k, n in locs if k], key=lambda x: -x['n'])[:60],
                'disks': [{'k': k, 'n': n} for k, n in disks if k and k[0].isalpha() and k[1] == ':'],
                'subs': sorted([{'cat': c, 'k': s, 'n': n} for c, s, n in subs if s], key=lambda x: -x['n'])[:80],
                'tags': sorted([{'name': k, 'n': n} for k, n in tags], key=lambda x: (-x['n'], x['name']))[:80],
                'colors': sorted([{'hex': k, 'n': n} for k, n in color_counts.items()],
                                 key=lambda x: (-x['n'], x['hex']))[:24],
                'fav': favs, 'trash': _trash_count(), 'meta': META_JOB}
        _STATS_CACHE[key] = data
        self._json(data)

    def api_items(self, q):
        def gv(k, d=''):
            return (q.get(k) or [d])[0]

        p = {'type': gv('type', '全部'), 'cat': gv('cat', '全部'), 'loc': gv('loc', '全部'),
             'sub': gv('sub', ''), 'q': gv('q', '').strip(), 'ext': gv('ext', ''), 'recent': gv('recent', ''),
             'disk': gv('disk', ''), 'tag': gv('tag', ''), 'fav': gv('fav', ''),
             'orient': gv('orient', ''), 'minw': gv('minw', ''), 'minh': gv('minh', ''),
             'alpha': gv('alpha', ''), 'durmin': gv('durmin', ''), 'durmax': gv('durmax', ''),
             'color': gv('color', ''), 'collection': gv('collection', ''), 'unuseddays': gv('unuseddays', '')}
        sort = gv('sort', 'time')
        try:
            offset = max(0, int(gv('offset', '0')))
            limit = min(200, max(1, int(gv('limit', '120'))))
        except ValueError:
            offset, limit = 0, 120

        wsql, args = _filter(p)
        orders = {'name': 'name COLLATE NOCASE', 'time': 'mtime DESC', 'size': 'size DESC', 'path': 'path COLLATE NOCASE',
                  'pixels': '(COALESCE(w,0)*COALESCE(h,0)) DESC'}
        order = orders.get(sort, orders['time'])

        con = connect()
        total = con.execute('SELECT COUNT(*) FROM items ' + wsql, args).fetchone()[0]
        rows = con.execute(
            'SELECT id,name,ext,media,size,mtime,loc,cat,w,h,path,sub,'
            '(SELECT 1 FROM fav f WHERE f.item_id=items.id) fav,'
            '(SELECT group_concat(t.name,\'|\') FROM item_tags it JOIN tags t ON t.id=it.tag_id WHERE it.item_id=items.id) tags,'
            'auto_tags,colors,exported_at,substr(content,1,120) snip'
            ' FROM items ' + wsql +
            ' ORDER BY ' + order + ' LIMIT ? OFFSET ?', args + [limit, offset]).fetchall()
        con.close()
        items = [{'id': r[0], 'name': r[1], 'ext': r[2], 'media': r[3], 'size': r[4],
                  'mtime': r[5], 'loc': r[6], 'cat': r[7], 'w': r[8], 'h': r[9], 'path': r[10],
                  'sub': r[11] or '', 'fav': bool(r[12]), 'tags': (r[13] or '').split('|') if r[13] else [],
                  'auto_tags': (r[14] or '').split(',') if r[14] else [],
                  'colors': (r[15] or '').split(',') if (r[15] and r[15] != '-') else [],
                  'exported_at': r[16] or 0, 'snip': r[17] or '',
                  'why': _match_why(p['q'], r[1], r[10], r[17], r[14] or '')}
                 for r in rows]
        self._json({'total': total, 'items': items, 'offset': offset})

    def api_item(self, item_id):
        con = connect()
        r = con.execute('SELECT id,name,ext,media,size,mtime,loc,cat,w,h,path,sub,'
                        '(SELECT 1 FROM fav f WHERE f.item_id=items.id),'
                        '(SELECT group_concat(t.name,\'|\') FROM item_tags it JOIN tags t ON t.id=it.tag_id WHERE it.item_id=items.id),'
                        'auto_tags,colors,exported_at,substr(content,1,120)'
                        ' FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not r:
            self._json({'error': 'not found'}, 404)
            return
        self._json({'id': r[0], 'name': r[1], 'ext': r[2], 'media': r[3], 'size': r[4], 'mtime': r[5],
                    'loc': r[6], 'cat': r[7], 'w': r[8], 'h': r[9], 'path': r[10], 'sub': r[11] or '',
                    'fav': bool(r[12]), 'tags': (r[13] or '').split('|') if r[13] else [],
                    'auto_tags': (r[14] or '').split(',') if r[14] else [],
                    'colors': (r[15] or '').split(',') if (r[15] and r[15] != '-') else [],
                    'exported_at': r[16] or 0, 'snip': r[17] or ''})

    def api_albums(self):
        key = ('albums', _DATA_VER)
        cached = _STATS_CACHE.get(key)
        if cached is not None:
            self._json(cached)
            return
        con = connect()
        cats = con.execute('SELECT cat, COUNT(*) c FROM items GROUP BY cat ORDER BY c DESC').fetchall()
        specs = [
            {'key': 'fav', 'name': '★ 我的收藏', 'type': '全部', 'cat': '全部', 'fav': '1'},
            {'key': 'recent7', 'name': '最近 7 天', 'type': '全部', 'cat': '全部', 'recent': '7'},
            {'key': 'recent30', 'name': '最近 30 天', 'type': '全部', 'cat': '全部', 'recent': '30'},
            {'key': 'all', 'name': '全部素材', 'type': '全部', 'cat': '全部'},
            {'key': 'img', 'name': '图片', 'type': '图片', 'cat': '全部'},
            {'key': 'video', 'name': '视频', 'type': '视频', 'cat': '全部'},
            {'key': 'audio', 'name': '音频', 'type': '音频', 'cat': '全部'},
            {'key': 'gif', 'name': '动图 GIF', 'type': '图片', 'cat': '全部', 'ext': '.gif'},
        ]
        for c, n in cats:
            if c in ('图片', '视频', '音频'):
                continue
            specs.append({'key': 'cat:' + c, 'name': c, 'type': '全部', 'cat': c})
        # 细分相册：项目里的部件（特效/界面/茶叶…）单独成册
        subs = con.execute("SELECT cat, sub, COUNT(*) c FROM items WHERE sub<>'' "
                           "GROUP BY cat, sub HAVING c >= 12 ORDER BY c DESC LIMIT 12").fetchall()
        for c, s, n in subs:
            specs.append({'key': 'sub:' + c + '|' + s, 'name': s, 'type': '全部', 'cat': c, 'sub': s})
        tags = con.execute('SELECT t.name,COUNT(it.item_id) c FROM tags t JOIN item_tags it ON it.tag_id=t.id'
                           ' JOIN items i ON i.id=it.item_id GROUP BY t.id HAVING c>0 ORDER BY c DESC LIMIT 16').fetchall()
        for name, n in tags:
            specs.append({'key': 'tag:' + name, 'name': '# ' + name, 'type': '全部', 'cat': '全部', 'tag': name})
        out = []
        for sp in specs:
            wsql, args = _filter(sp)
            n = con.execute('SELECT COUNT(*) FROM items ' + wsql, args).fetchone()[0]
            if n == 0:
                continue
            covers = [r[0] for r in con.execute(
                'SELECT id FROM items ' + wsql + ' ORDER BY mtime DESC LIMIT 4', args).fetchall()]
            out.append({'key': sp['key'], 'name': sp['name'], 'n': n, 'covers': covers, 'spec': sp})
        con.close()
        data = {'albums': out}
        _STATS_CACHE[key] = data
        self._json(data)

    def serve_docpage(self, item_id, q):
        """/docpage/<id>            → 总页数 / 转换状态
           /docpage/<id>?p=3&w=1400 → 第 3 页的 webp"""
        row = doc_item_row(item_id)
        if not row:
            self._json({'ok': False, 'msg': '条目不存在'})
            return
        ext = (row[1] or '').lower()
        if ext not in _DOC_EXT:
            self._json({'ok': False, 'msg': '这个格式不能翻页，用系统程序打开'})
            return
        if not os.path.exists(row[4]):
            self._json({'ok': False, 'msg': '文件已不在原位'})
            return
        try:
            pdf = _doc_pdf_for(item_id, row)
        except DocPending:
            self._json({'ok': True, 'state': 'converting', 'pages': 0,
                        'msg': '正在把演示文稿转成可翻页的预览，第一次要十几秒…'})
            return
        except Exception as e:
            self._json({'ok': False, 'state': 'error', 'msg': str(e)[:220]})
            return
        try:
            pages = _pdf_pages_cached(pdf)
        except Exception:
            self._json({'ok': False, 'state': 'error',
                        'msg': '这份文档读不出来，可能文件损坏或被加密了'})
            return
        pno = (q.get('p') or [''])[0].strip()
        if not pno:
            self._json({'ok': True, 'state': 'ready', 'pages': pages, 'kind': ext.lstrip('.')})
            return
        try:
            pno = int(pno)
        except ValueError:
            pno = 1
        pno = max(1, min(pages, pno))
        try:
            width = int((q.get('w') or ['1400'])[0])
        except ValueError:
            width = 1400
        try:
            out = _pdf_page_image(pdf, pno, width)
        except Exception as e:
            self._json({'ok': False, 'msg': '这一页渲染失败：' + str(e)[:160]})
            return
        try:
            with open(out, 'rb') as f:
                data = f.read()
        except OSError:
            self._json({'ok': False, 'msg': '预览读取失败'})
            return
        self._send(200, data, 'image/webp', {'Cache-Control': 'max-age=86400'})

    def serve_thumb(self, item_id):
        con = connect()
        row = con.execute('SELECT path, mtime, media, ext FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row:
            self._send(404, '', 'image/webp')
            return
        path, mtime, media, ext = row
        out = thumb_for(item_id, path, mtime, media, ext)
        if not out:
            self._send(404, '', 'image/webp')
            return
        try:
            with open(out, 'rb') as f:
                data = f.read()
        except OSError:
            self._send(404, '', 'image/webp')
            return
        self._send(200, data, 'image/webp', {'Cache-Control': 'max-age=86400'})

    def serve_preview(self, item_id):
        con = connect()
        row = con.execute('SELECT path, ext, mtime FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row:
            self._send(404, '没有这个文件', 'text/plain; charset=utf-8')
            return
        path, ext, mtime = row
        ext = (ext or '').lower()
        if ext in BROWSER_IMG:
            self.serve_file(item_id)
            return
        out = preview_for(item_id, path, mtime)
        if not out:
            self._send(404, '这个格式解不出来（可能损坏或需要专用插件）：' + ext, 'text/plain; charset=utf-8')
            return
        try:
            with open(out, 'rb') as f:
                data = f.read()
        except OSError:
            self._send(404, '预览文件读取失败', 'text/plain; charset=utf-8')
            return
        self._send(200, data, 'image/png', {'Cache-Control': 'max-age=86400'})

    def serve_file(self, item_id):
        con = connect()
        row = con.execute('SELECT path, ext FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row:
            self._send(404, '', 'text/plain')
            return
        path, ext = row
        if not os.path.exists(path):
            self._send(404, '文件已不在原位', 'text/plain; charset=utf-8')
            return
        ctype = {
            '.mp4': 'video/mp4', '.webm': 'video/webm', '.mov': 'video/quicktime', '.mkv': 'video/x-matroska',
            '.mp3': 'audio/mpeg', '.wav': 'audio/wav', '.m4a': 'audio/mp4', '.ogg': 'audio/ogg',
            '.flac': 'audio/flac', '.png': 'image/png', '.jpg': 'image/jpeg', '.jpeg': 'image/jpeg',
            '.webp': 'image/webp', '.gif': 'image/gif', '.svg': 'image/svg+xml', '.bmp': 'image/bmp',
            '.ico': 'image/x-icon', '.avif': 'image/avif', '.tif': 'image/tiff', '.tiff': 'image/tiff',
        }.get(ext, 'application/octet-stream')

        size = os.path.getsize(path)
        rng = self.headers.get('Range')
        start, end = 0, size - 1
        if rng and rng.startswith('bytes='):
            m = re.match(r'bytes=(\d*)-(\d*)', rng)
            if m:
                if m.group(1):
                    start = int(m.group(1))
                if m.group(2):
                    end = min(int(m.group(2)), size - 1)
                if start > end:
                    start, end = 0, size - 1
        length = end - start + 1
        code = 206 if rng else 200
        self.send_response(code)
        self.send_header('Content-Type', ctype)
        self.send_header('Accept-Ranges', 'bytes')
        self.send_header('Content-Length', str(length))
        if rng:
            self.send_header('Content-Range', 'bytes %d-%d/%d' % (start, end, size))
        self.end_headers()
        if self.command == 'HEAD':
            return
        try:
            with open(path, 'rb') as f:
                f.seek(start)
                left = length
                while left > 0:
                    chunk = f.read(min(262144, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
        except (BrokenPipeError, ConnectionAbortedError):
            pass

    def _send_path(self, path, ctype):
        """按 Range 把一个本地文件发给浏览器"""
        size = os.path.getsize(path)
        rng = self.headers.get('Range')
        start, end = 0, size - 1
        if rng and rng.startswith('bytes='):
            m = re.match(r'bytes=(\d*)-(\d*)', rng)
            if m:
                if m.group(1):
                    start = int(m.group(1))
                if m.group(2):
                    end = min(int(m.group(2)), size - 1)
                if start > end:
                    start, end = 0, size - 1
        length = end - start + 1
        code = 206 if rng else 200
        self.send_response(code)
        self.send_header('Content-Type', ctype)
        self.send_header('Accept-Ranges', 'bytes')
        self.send_header('Content-Length', str(length))
        if rng:
            self.send_header('Content-Range', 'bytes %d-%d/%d' % (start, end, size))
        self.end_headers()
        if self.command == 'HEAD':
            return
        try:
            with open(path, 'rb') as f:
                f.seek(start)
                left = length
                while left > 0:
                    chunk = f.read(min(262144, left))
                    if not chunk:
                        break
                    self.wfile.write(chunk)
                    left -= len(chunk)
        except (BrokenPipeError, ConnectionAbortedError):
            pass

    def serve_play(self, item_id):
        con = connect()
        row = con.execute('SELECT mtime, ext FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row:
            self._send(404, '', 'text/plain')
            return
        mtime, ext = row
        out = play_cache_path(item_id, mtime)
        if not os.path.exists(out):
            self._send(404, '还没转好，先刷新一下', 'text/plain; charset=utf-8')
            return
        self._send_path(out, 'video/mp4')

    def api_mpvplay(self, item_id):
        con = connect()
        row = con.execute('SELECT path, name FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row:
            self._json({'ok': False, 'msg': '没有这条记录'}, 404)
            return
        path, name = row
        if not os.path.exists(path):
            self._json({'ok': False, 'msg': '文件已不在原位'})
            return
        ok, msg = launch_mpv(path, name)
        self._json({'ok': ok, 'msg': msg})

    def api_playprep(self, item_id, q=None):
        allow = ((q or {}).get('transcode') or ['0'])[0] in ('1', 'true', 'yes')
        con = connect()
        row = con.execute('SELECT path, ext, mtime FROM items WHERE id=?', (item_id,)).fetchone()
        con.close()
        if not row:
            self._json({'ok': False, 'mode': 'error', 'msg': '没有这条记录'}, 404)
            return
        path, ext, mtime = row
        if not os.path.exists(path):
            self._json({'ok': False, 'mode': 'error', 'msg': '文件已不在原位'})
            return
        try:
            st = play_state(item_id, path, mtime, ext, allow_transcode=allow)
            st['ok'] = st.get('mode') != 'error'
            self._json(st)
        except Exception as e:
            self._json({'ok': False, 'mode': 'error', 'msg': '准备播放失败：' + str(e)[:120]})

    def api_open(self, item_id, mode):
        con = connect()
        row = con.execute('SELECT path, w, h FROM items WHERE id=?', (item_id,)).fetchone()
        if not row:
            con.close()
            self._json({'ok': False, 'msg': '没有这条记录'}, 404)
            return
        path, w, h = row
        if not os.path.exists(path):
            con.close()
            self._json({'ok': False, 'msg': '文件已不在原位'}, 404)
            return
        try:
            if mode == 'reveal':
                subprocess.Popen('explorer /select,"%s"' % path)
            else:
                os.startfile(path)
        except Exception as e:
            con.close()
            self._json({'ok': False, 'msg': str(e)}, 500)
            return
        # 顺手补上图片尺寸
        if w is None and media_of(os.path.splitext(path)[1]):
            ww, hh = image_size(path)
            if ww:
                con.execute('UPDATE items SET w=?, h=? WHERE id=?', (ww, hh, item_id))
                con.commit()
        con.close()
        self._json({'ok': True})


def _row_path(item_id):
    con = connect()
    row = con.execute('SELECT path, name, ext, size, mtime FROM items WHERE id=?', (item_id,)).fetchone()
    con.close()
    return row


def set_explorer_clipboard(path, cut=False):
    """把文件放进 Windows 剪贴板（CF_HDROP），资源管理器里可直接粘贴；cut=True 为剪切"""
    import ctypes, struct
    from ctypes import wintypes
    k32 = ctypes.windll.kernel32
    u32 = ctypes.windll.user32
    u32.SetClipboardData.argtypes = [wintypes.UINT, ctypes.c_void_p]
    u32.SetClipboardData.restype = ctypes.c_void_p
    u32.RegisterClipboardFormatW.argtypes = [wintypes.LPCWSTR]
    u32.RegisterClipboardFormatW.restype = wintypes.UINT
    k32.GlobalAlloc.argtypes = [wintypes.UINT, ctypes.c_size_t]
    k32.GlobalAlloc.restype = ctypes.c_void_p
    k32.GlobalLock.argtypes = [ctypes.c_void_p]
    k32.GlobalLock.restype = ctypes.c_void_p
    k32.GlobalUnlock.argtypes = [ctypes.c_void_p]
    k32.GlobalFree.argtypes = [ctypes.c_void_p]

    def _put(fmt, data):
        h = k32.GlobalAlloc(0x0002, len(data))  # GMEM_MOVEABLE
        if not h:
            raise OSError('GlobalAlloc 失败')
        p = k32.GlobalLock(h)
        ctypes.memmove(p, data, len(data))
        k32.GlobalUnlock(h)
        if not u32.SetClipboardData(fmt, h):
            k32.GlobalFree(h)
            raise OSError('SetClipboardData 失败')

    # DROPFILES 头：pFiles=20, pt=(0,0), fNC=0, fWide=1，后面是双 null 结尾的 UTF-16 路径
    files = path.encode('utf-16-le') + b'\x00\x00' + b'\x00\x00'
    blob = struct.pack('<IiiII', 20, 0, 0, 0, 1) + files
    if not u32.OpenClipboard(None):
        raise OSError('剪贴板被别的程序占用')
    try:
        u32.EmptyClipboard()
        _put(15, blob)  # CF_HDROP
        fmt = u32.RegisterClipboardFormatW('Preferred DropEffect')
        if fmt:
            _put(fmt, struct.pack('<I', 2 if cut else 1))
    finally:
        u32.CloseClipboard()


def recycle_file(path):
    """用 Windows 回收站删除（Microsoft.VisualBasic），不弹确认框、不留黑窗"""
    import base64
    script = ("Add-Type -AssemblyName Microsoft.VisualBasic;"
              "[Microsoft.VisualBasic.FileIO.FileSystem]::DeleteFile($env:ML_TARGET,"
              "'OnlyErrorDialogs','SendToRecycleBin')")
    enc = base64.b64encode(script.encode('utf-16-le')).decode('ascii')
    env = dict(os.environ)
    env['ML_TARGET'] = path
    flags = getattr(subprocess, 'CREATE_NO_WINDOW', 0)
    r = subprocess.run([os.path.join(os.environ.get('SystemRoot', r'C:\Windows'),
                                     'System32', 'WindowsPowerShell', 'v1.0', 'powershell.exe'),
                        '-NoProfile', '-NonInteractive', '-WindowStyle', 'Hidden',
                        '-EncodedCommand', enc],
                       env=env, capture_output=True, creationflags=flags, timeout=30)
    if os.path.exists(path):
        msg = (r.stderr or b'').decode('utf-8', 'ignore').strip() or '删除失败（可能没有回收站权限）'
        return False, msg
    return True, '已移到回收站'


def api_delete(self, item_id):
    api_trash_add(self, str(item_id))


def api_batch_delete(self, ids_s):
    api_trash_add(self, ids_s)


def api_rename(self, item_id, new_name):
    row = _row_path(item_id)
    if not row:
        self._json({'ok': False, 'msg': '没有这条记录'}, 404)
        return
    path, name, ext, size, mtime = row
    if not os.path.exists(path):
        self._json({'ok': False, 'msg': '文件已不在原位，无法重命名'}, 404)
        return
    new_name = (new_name or '').strip()
    if not new_name:
        self._json({'ok': False, 'msg': '文件名不能为空'}, 400)
        return
    if any(ch in new_name for ch in '\\/:*?"<>|') or new_name in ('.', '..'):
        self._json({'ok': False, 'msg': '文件名不能包含 \\ / : * ? " < > |'}, 400)
        return
    if os.path.splitext(new_name)[1] == '' and ext:
        new_name += ext
    folder = os.path.dirname(path)
    target = os.path.join(folder, new_name)
    if os.path.normcase(target) == os.path.normcase(path):
        self._json({'ok': True, 'msg': '文件名没有变化'})
        return
    if os.path.exists(target):
        self._json({'ok': False, 'msg': '同目录下已经有同名文件'}, 400)
        return
    try:
        os.rename(path, target)
    except OSError as e:
        self._json({'ok': False, 'msg': '重命名失败：' + e.strerror}, 500)
        return
    st = os.stat(target)
    n_ext = os.path.splitext(new_name)[1].lower()
    old_media = media_of(ext)
    new_media = media_of(n_ext)
    con = connect()
    if new_media != old_media:
        con.execute('UPDATE items SET path=?, name=?, ext=?, media=?, size=?, mtime=?, cat=?, sub=?, '
                    'w=NULL, h=NULL, alpha=0, dur=0, phash=\'\', hash_mtime=0, meta_state=0 WHERE id=?',
                    (target, new_name, n_ext, new_media, st.st_size, int(st.st_mtime),
                     guess_cat(target, new_media), sub_of(target, new_media), item_id))
    else:
        con.execute('UPDATE items SET path=?, name=?, ext=?, size=?, mtime=?, cat=?, sub=? WHERE id=?',
                    (target, new_name, n_ext, st.st_size, int(st.st_mtime),
                     guess_cat(target, new_media), sub_of(target, new_media), item_id))
    con.commit(); con.close()
    bump_data()
    if new_media in ('图片', '视频'):
        start_meta_index()
    self._json({'ok': True, 'msg': '已重命名为 ' + new_name, 'name': new_name, 'path': target})


def api_clip(self, item_id, cut):
    row = _row_path(item_id)
    if not row:
        self._json({'ok': False, 'msg': '没有这条记录'}, 404)
        return
    path = row[0]
    if not os.path.exists(path):
        self._json({'ok': False, 'msg': '文件已不在原位'}, 404)
        return
    try:
        set_explorer_clipboard(path, cut)
    except Exception as e:
        self._json({'ok': False, 'msg': '复制到剪贴板失败：' + str(e)}, 500)
        return
    self._json({'ok': True, 'msg': '已剪切，可到资源管理器粘贴' if cut else '已复制，可到资源管理器粘贴'})


def find_running():
    """看看是不是已经有素材库在跑，有就返回它的地址（优先读运行端口，避免逐端口探测拖慢启动）"""
    ports = []
    try:
        with open(os.path.join(IDX, 'runtime_port.txt'), 'r', encoding='ascii') as f:
            p = int(f.read().strip())
        if 8765 <= p <= 8785:
            ports.append(p)
    except Exception:
        pass
    ports.append(8765)
    for port in dict.fromkeys(ports):
        s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
        s.settimeout(0.08)
        try:
            if s.connect_ex(('127.0.0.1', port)) != 0:
                continue
        finally:
            s.close()
        url = 'http://127.0.0.1:%d/' % port
        try:
            with urllib.request.urlopen(url + 'api/facets', timeout=0.25) as r:
                data = json.loads(r.read().decode('utf-8'))
            if 'total' in data and 'cats' in data:
                return url
        except Exception:
            continue
    return None


def db_count():
    if not os.path.exists(DB):
        return 0
    try:
        con = sqlite3.connect(DB, timeout=10)
        n = con.execute('SELECT COUNT(*) FROM items').fetchone()[0]
        con.close()
        return n
    except Exception:
        return 0


def _low_priority():
    """后台扫描/查重降到低优先级，前台用电脑不被拖慢"""
    if os.name != 'nt':
        return
    try:
        import ctypes
        ctypes.windll.kernel32.SetThreadPriority(ctypes.windll.kernel32.GetCurrentThread(), -1)
    except Exception:
        pass


def scan_in_thread():
    """后台扫描，进度写进 PROGRESS，界面上的进度条靠它刷新"""
    _low_priority()
    try:
        do_scan()
    except Exception as e:
        set_progress(phase='error', msg=str(e))
        print('扫描失败：%s' % e)


def _port_busy(port):
    """端口已被别的程序占着（包括 0.0.0.0 绑定）就跳过，避免串到别的服务。"""
    s = socket.socket(socket.AF_INET, socket.SOCK_STREAM)
    s.settimeout(0.15)
    try:
        return s.connect_ex(('127.0.0.1', int(port))) == 0
    finally:
        s.close()

def start_http(quiet=False, defer_scan=False):
    """起本地服务（后台线程跑），返回 (url, httpd, scanning)。已经有实例就直接返回它的地址"""
    running = find_running()
    if running:
        return running, None, False
    need = db_count() == 0
    if need and not defer_scan:
        if not quiet:
            print('还没有索引，先扫描一遍…')
        do_scan()
        need = False
    if not os.path.exists(app_html_file()):
        raise RuntimeError('缺少 _工具\\app.html')
    port = 8765
    for _ in range(20):
        if _port_busy(port):
            port += 1
            continue
        try:
            httpd = ThreadingHTTPServer(('127.0.0.1', port), Handler)
            break
        except OSError:
            port += 1
    else:
        raise RuntimeError('找不到可用端口')
    url = 'http://127.0.0.1:%d/' % port
    try:
        with open(os.path.join(IDX, 'runtime_port.txt'), 'w', encoding='ascii') as f:
            f.write(str(port))
    except Exception:
        pass
    threading.Thread(target=httpd.serve_forever, daemon=True).start()
    threading.Thread(target=auto_scan_loop, daemon=True).start()
    start_watch()
    start_meta_index()
    if need:
        set_progress(phase='scan', scanned=0, roots=0, ri=0, root='',
                     t0=time.time(), total_db=0, msg='正在准备扫描…')
        threading.Thread(target=scan_in_thread, daemon=True).start()
    return url, httpd, need


def serve(no_open=False):
    if os.name == 'nt':
        try:
            import ctypes
            ctypes.windll.kernel32.SetConsoleTitleW('素材坞 · AssetDock')
        except Exception:
            pass
    url, httpd, _scan = start_http()
    if httpd is None:
        print('素材坞已经在运行：' + url)
        if not no_open:
            webbrowser.open(url)
        return
    print('素材坞已启动：' + url)
    print('关掉窗口即停止服务。开着的时候新素材会实时进库，另有 6 小时一次的兜底补扫。')
    if not no_open:
        threading.Timer(1.0, lambda: webbrowser.open(url)).start()
    try:
        threading.Event().wait()
    except KeyboardInterrupt:
        print('已停止')


LOADING_HTML = """<!doctype html><html lang="zh-CN"><meta charset="utf-8">
<title>素材坞</title>
<style>
  :root{--acc:#8b6cff;--acc2:#4bd1c4;--txt:#e8ecf4;--dim:#8b93a7;--dim2:#5d6478;--line:rgba(49,58,76,.7)}
  *{box-sizing:border-box}
  body{margin:0;min-height:100vh;background:#0f1116;color:var(--txt);
    font-family:'Microsoft YaHei UI',system-ui,-apple-system,sans-serif;
    display:flex;align-items:center;justify-content:center;overflow:hidden}
  body::before{content:'';position:fixed;inset:-20%;pointer-events:none;
    background:radial-gradient(520px 420px at 22% 18%,rgba(139,108,255,.16),transparent 70%),
                radial-gradient(560px 460px at 78% 82%,rgba(75,209,196,.12),transparent 72%)}
  .wrap{position:relative;width:min(560px,86vw);text-align:center}
  .logo{width:54px;height:54px;margin:0 auto 18px;display:grid;grid-template-columns:1fr 1fr;
    grid-template-rows:1fr 1fr;gap:3px;padding:4px;border-radius:14px;
    background:#0b0d12;border:1px solid rgba(255,255,255,.06);box-shadow:0 10px 30px rgba(0,0,0,.5)}
  .logo i{border-radius:5px;display:block}
  .logo i:nth-child(1){background:linear-gradient(135deg,#a78bfa,#7c5cff)}
  .logo i:nth-child(2){background:linear-gradient(135deg,#5eead4,#2fb6a8)}
  .logo i:nth-child(3){background:linear-gradient(135deg,#fbbf24,#f59e0b)}
  .logo i:nth-child(4){background:linear-gradient(135deg,#f472b6,#e11d63)}
  h1{font-size:23px;letter-spacing:2px;margin:0 0 8px;font-weight:600}
  .sub{font-size:13px;color:var(--dim);margin-bottom:26px}
  .bar{position:relative;height:8px;border-radius:99px;background:rgba(255,255,255,.055);
    overflow:hidden;border:1px solid rgba(255,255,255,.06)}
  .bar::after{content:'';position:absolute;top:0;bottom:0;width:42%;border-radius:99px;
    background:linear-gradient(90deg,var(--acc),var(--acc2));
    animation:slide 1.35s cubic-bezier(.45,0,.55,1) infinite;box-shadow:0 0 16px rgba(139,108,255,.45)}
  .bar.done{background:linear-gradient(90deg,rgba(139,108,255,.5),rgba(75,209,196,.5))}
  .bar.done::after{width:100%;animation:none}
  @keyframes slide{0%{left:-45%}100%{left:100%}}
  .nums{display:flex;justify-content:center;gap:26px;margin:22px 0 6px;flex-wrap:wrap}
  .k{font-size:11px;letter-spacing:1.2px;color:var(--dim2);text-transform:uppercase}
  .v{font-size:19px;font-weight:600;margin-top:4px;font-variant-numeric:tabular-nums}
  .v em{font-style:normal;font-size:11.5px;color:var(--dim);margin-left:3px;font-weight:400}
  .path{font-size:11.5px;color:var(--dim2);margin-top:16px;height:18px;
    white-space:nowrap;overflow:hidden;text-overflow:ellipsis;direction:rtl;text-align:center}
  .tip{font-size:12px;color:#4f5669;margin-top:26px;line-height:1.9}
  .err{color:#f87171;font-size:12.5px;margin-top:14px;white-space:pre-wrap}
</style>
<body>
<div class="wrap">
  <div class="logo"><i></i><i></i><i></i><i></i></div>
  <h1>素材坞</h1>
  <div class="sub" id="sub">正在本地建立索引，只记录位置，不复制、不改动任何文件</div>
  <div class="bar" id="bar"></div>
  <div class="nums">
    <div><div class="k">已扫描</div><div class="v" id="n1">0<em>个文件</em></div></div>
    <div><div class="k">已用时间</div><div class="v" id="n2">0<em>秒</em></div></div>
    <div><div class="k">扫描位置</div><div class="v" id="n3">—</div></div>
  </div>
  <div class="path" id="path"></div>
  <div class="tip">首次启动只扫这一次，之后就是秒开；也可以先最小化，扫完自动进入相册</div>
  <div class="err" id="err"></div>
</div>
<script>
  const el = id => document.getElementById(id);
  let started = false, errorShown = false;
  const num = n => (n || 0).toLocaleString();
  function render(p){
    started = true;
    el('n1').innerHTML = num(p.scanned) + '<em>个文件</em>';
    el('n2').innerHTML = Math.round(p.elapsed || 0) + '<em>秒</em>';
    el('n3').textContent = p.roots ? (p.ri + '/' + p.roots) : '—';
    el('path').textContent = p.msg || '';
    if (p.phase === 'ready'){
      el('bar').classList.add('done');
      el('sub').textContent = '索引完成，共 ' + num(p.total_db) + ' 个媒体文件，正在打开相册…';
      el('path').textContent = '';
      setTimeout(() => location.replace('/'), 700);
      return true;
    }
    if (p.phase === 'error'){
      el('err').textContent = '扫描出错：' + (p.msg || '未知错误') + '。可以关掉窗口重开，或双击 更新索引.bat 看详细报错。';
      return true;
    }
    return false;
  }
  async function tick(){
    try {
      const r = await fetch('/api/progress', {cache:'no-store'});
      const p = await r.json();
      if (render(p)) return;
      if (!p.phase || p.phase === 'idle') el('sub').textContent = '正在准备扫描…';
    } catch (e) {
      if (!started && !errorShown){ errorShown = true; el('path').textContent = '正在启动本地服务…'; }
    }
    setTimeout(tick, 700);
  }
  tick();
</script>
</body></html>"""


def icon_file():
    p = os.path.join(TOOLS, 'icon.ico')
    if os.path.exists(p):
        return p
    mei = getattr(sys, '_MEIPASS', '')
    if mei:
        q = os.path.join(mei, 'icon.ico')
        if os.path.exists(q):
            return q
    return None


def set_window_icon(title=APP_NAME, timeout=20):
    """给原生窗口和任务栏换成自己的图标（WebView2 窗体默认是 Python 图标）"""
    if os.name != 'nt':
        return
    try:
        import ctypes
        u = ctypes.windll.user32
        ico = icon_file()
        if not ico:
            return
        hwnd = 0
        t0 = time.time()
        while time.time() - t0 < timeout:
            hwnd = u.FindWindowW(None, title)
            if hwnd:
                break
            time.sleep(0.15)
        if not hwnd:
            return
        IMAGE_ICON, LR_LOADFROMFILE, LR_DEFAULTSIZE, WM_SETICON = 1, 0x10, 0x40, 0x80
        big = u.LoadImageW(None, ico, IMAGE_ICON, 0, 0, LR_LOADFROMFILE | LR_DEFAULTSIZE)
        small = u.LoadImageW(None, ico, IMAGE_ICON, 16, 16, LR_LOADFROMFILE)
        if big:
            u.SendMessageW(hwnd, WM_SETICON, 1, big)
        if small:
            u.SendMessageW(hwnd, WM_SETICON, 0, small)
    except Exception:
        pass


_MUTEX = []


def acquire_single_instance(name='Local\\AssetDockWindow'):
    """只允许一个窗口实例：已经有一个在跑就返回 False（顺便把它叫到前台）"""
    if os.name != 'nt':
        return True
    try:
        import ctypes
        k = ctypes.windll.kernel32
        h = k.CreateMutexW(None, False, name)
        _MUTEX.append(h)  # 句柄必须留着，否则互斥量会被释放
        if k.GetLastError() == 183:  # ERROR_ALREADY_EXISTS
            return False
    except Exception:
        return True
    return True


def focus_existing_window(title=APP_NAME):
    if os.name != 'nt':
        return False
    try:
        import ctypes
        u = ctypes.windll.user32
        hwnd = u.FindWindowW(None, title)
        if not hwnd:
            return False
        u.ShowWindow(hwnd, 9)       # SW_RESTORE
        u.SetForegroundWindow(hwnd)
        return True
    except Exception:
        return False


def close_splash(delay=1.2):
    """打包时用 --splash 的启动图，主窗口出来后关掉它（源码运行没有这个模块）"""
    def _close():
        try:
            import pyi_splash
            pyi_splash.close()
        except Exception:
            pass
    threading.Timer(delay, _close).start()


HOTKEY_READY = {'ok': False, 'msg': ''}


def register_hotkey(callback, key=0x20, mods=0x0003):
    """全局 Ctrl+Alt+Space：唤起素材坞并把焦点放到搜索框"""
    if os.name != 'nt':
        return False

    def loop():
        try:
            import ctypes
            from ctypes import wintypes
            u = ctypes.windll.user32
            u.RegisterHotKey.argtypes = [wintypes.HWND, ctypes.c_int, wintypes.UINT, wintypes.UINT]
            u.RegisterHotKey.restype = wintypes.BOOL
            if not u.RegisterHotKey(None, 917, mods, key):
                HOTKEY_READY.update(ok=False, msg='快捷键被其他程序占用')
                return
            HOTKEY_READY.update(ok=True, msg='Ctrl+Alt+Space 已启用')
            msg = wintypes.MSG()
            while u.GetMessageW(ctypes.byref(msg), None, 0, 0) > 0:
                if msg.message == 0x0312:  # WM_HOTKEY
                    try:
                        callback()
                    except Exception:
                        pass
        except Exception as e:
            HOTKEY_READY.update(ok=False, msg=str(e))

    threading.Thread(target=loop, daemon=True).start()
    return True


def request_existing_open(path):
    """把“打开方式”带进来的文件路径交给已在运行的窗口。"""
    try:
        from urllib.request import urlopen
        base = find_running()
        if not base:
            return False
        urlopen(base.rstrip('/') + '/api/open_external?path=' + quote(os.path.abspath(path)),
                timeout=3).read()
        return True
    except Exception:
        return False


def gui(open_path=''):
    """原生窗口模式：不开浏览器、不占命令行窗口"""
    if not acquire_single_instance():
        if open_path and request_existing_open(open_path):
            print('素材坞已经在运行，已把文件交给原窗口')
            return
        focus_existing_window()
        print('素材坞已经在运行，已切回原窗口')
        return
    try:
        import webview
    except Exception as e:
        # 没装 WebView2 之类的情况，退回浏览器
        url, _h, _s = start_http()
        webbrowser.open(url)
        print('GUI 组件不可用（%s），已改用浏览器打开：%s' % (e, url))
        threading.Event().wait()
        return
    # 先起服务、再建窗口：有索引时直接进相册，省掉“加载页再跳转”的一次等待
    try:
        url, _h, scanning = start_http(quiet=True, defer_scan=True)
        start_url = url + ('loading' if scanning else '')
        if open_path:
            start_url += ('&' if '?' in start_url else '?') + 'q=' + quote(os.path.basename(open_path))
    except Exception as e:
        url = 'about:blank'
        start_url = 'data:text/html,' + quote('<body style="background:#0f1116;color:#e8ecf4;font-family:sans-serif;padding:40px">'
                                              '<h3>启动失败</h3><pre style="color:#e96">%s</pre></body>' % e)
        scanning = False
    win = webview.create_window(APP_NAME, start_url, width=1440, height=920,
                                min_size=(960, 640), background_color='#0f1116')
    GUI_CTX['win'] = win
    GUI_CTX['url'] = url
    quitting = {'v': False}
    tray_icon = {'v': None}

    def on_closing():
        # 关闭窗口不退出进程：隐藏到托盘，后台扫描/内容标注继续
        if quitting['v']:
            return True
        try:
            win.hide()
        except Exception:
            pass
        return False

    def show_window(icon=None, item=None):
        try:
            win.show()
            win.restore()
        except Exception:
            pass

    def rescan_now(icon=None, item=None):
        threading.Thread(target=do_scan, daemon=True).start()

    def quit_app(icon=None, item=None):
        quitting['v'] = True
        try:
            if tray_icon['v']:
                tray_icon['v'].stop()
        except Exception:
            pass
        try:
            win.destroy()
        except Exception:
            pass

    def run_tray():
        try:
            import pystray
            from PIL import Image
            ico = icon_file()
            img = Image.open(ico) if ico else Image.new('RGBA', (64, 64), (29, 33, 45, 255))
            menu = pystray.Menu(
                pystray.MenuItem('打开' + APP_NAME, show_window, default=True),
                pystray.MenuItem('立即补扫', rescan_now),
                pystray.MenuItem('退出', quit_app),
            )
            tray_icon['v'] = pystray.Icon('assetdock-v202', img, APP_NAME, menu)
            tray_icon['v'].run()
        except Exception as e:
            print('托盘启动失败：%s' % e)

    try:
        win.events.closing += on_closing
    except Exception as e:
        print('关闭事件挂载失败：%s' % e)
    threading.Thread(target=run_tray, daemon=True).start()

    def hotkey():
        show_window()
        try:
            win.evaluate_js('focusSearchFromHotkey && focusSearchFromHotkey()')
        except Exception:
            pass

    register_hotkey(hotkey)
    close_splash()
    threading.Thread(target=set_window_icon, daemon=True).start()
    webview.start()


def auto_scan_loop(interval=21600):
    """兜底补扫：文件监听开着时只做低频校账（6 小时一次），关掉时也还是 6 小时一次"""
    time.sleep(300)
    while True:
        try:
            if WATCH['on']:
                # 监听可能漏掉极端情况（跨盘移动、权限变化），低频对一次账
                print('· 定时对账（文件监听兜底）…')
            else:
                print('· 自动补扫…')
            do_scan()
        except Exception as e:
            print('  补扫失败：%s' % e)
        time.sleep(interval)


def main():
    # PPT 转 PDF 的独立子进程入口：只跑 COM，不开界面，也不碰索引
    if len(sys.argv) >= 4 and sys.argv[1] == '--ppt2pdf':
        try:
            _ppt_to_pdf_direct(sys.argv[2], sys.argv[3])
        except Exception as e:
            try:
                with open(sys.argv[3] + '.log', 'w', encoding='utf-8') as f:
                    f.write(str(e)[:500])
            except Exception:
                pass
            sys.exit(1)
        sys.exit(0)
    args = [a for a in sys.argv[1:]]
    cmd = args[0] if args else 'gui'
    open_path = ''
    if args and os.path.isfile(args[0]):
        open_path = args[0]
        args = ['gui']
        cmd = 'gui'
    if cmd.startswith('-'):
        args = ['gui'] + args
        cmd = 'gui'
    if cmd.startswith('scan'):
        do_scan(full=('--full' in args))
    elif cmd == 'serve':
        serve(no_open=('--no-open' in args))
    elif cmd == 'gui':
        gui(open_path)
    else:
        print(__doc__)


if __name__ == '__main__':
    main()


