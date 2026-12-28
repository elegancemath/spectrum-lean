"""Print exact imported Mathlib modules, limiting cache materialization."""
from pathlib import Path
import re
modules = set()
for path in Path("anc/src").rglob("*.lean"):
    modules.update(re.findall(r"^(?:(?:meta|public|private|all) )*import (?:all )?(Mathlib[\w.']*)", path.read_text(), re.M))
for module in sorted(modules):
    print(module)
