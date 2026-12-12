"""Keep the publication index and the pointwise guide linked to tracked files."""
import posixpath
import re
import subprocess
from pathlib import Path
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parents[1]
GUIDES = ("README.md", "Climb/Pointwise.md", "ThreeWay.md",
          "ThreeWayACB.md", "ThreeWayAAB.md")
LINK = re.compile(r"\]\(([^)\s]+)\)")


def local_links(name, contents):
    for link in LINK.findall(contents):
        url = urlsplit(link)
        if url.scheme or url.netloc or not url.path:
            continue
        yield posixpath.normpath(
            posixpath.join(posixpath.dirname(name), unquote(url.path))
        )


def check(tracked, guides):
    errors = []
    for name, contents in guides.items():
        links = set(local_links(name, contents))
        for path in sorted(links - tracked):
            errors.append(f"{name} links to missing or untracked file {path}")
        if name == "README.md":
            for path in sorted(tracked - links):
                if path == name or path.startswith("."):
                    continue
                if path.lower().endswith((".pdf", ".md")):
                    errors.append(f"Link {path} from README.md and state its review status.")
    return errors


if __name__ == "__main__":
    files = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
    tracked = set(files.decode("utf-8").strip("\0").split("\0"))
    guides = {name: (ROOT / name).read_text(encoding="utf-8") for name in GUIDES}
    errors = check(tracked, guides)
    if errors:
        raise SystemExit("\n".join(errors))
    print("All tracked research notes and PDFs are indexed. Local file links resolve.")
