"""Refresh the table between the d4table markers in D4.md from compute/d4table.py."""
import os
import re
import subprocess
import sys

root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
table = subprocess.run([sys.executable, "-I", os.path.join(root, "compute", "d4table.py")],
                       capture_output=True, text=True, check=True).stdout
p = os.path.join(root, "D4.md")
s = open(p).read()
s = re.sub(r"<!-- d4table begin -->.*?<!-- d4table end -->",
           lambda m: "<!-- d4table begin -->\n" + table + "<!-- d4table end -->", s, flags=re.S)
open(p, "w").write(s)
