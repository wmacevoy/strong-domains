"""The operation list Sound.lean proves sound is the one the generator reads: every function of
trusted/term.h an end may call (reader.py's TERM_OPS less exchange.py's CODEC_ONLY) is a field of
`Network.Sound`, and each of CODEC_ONLY has `Ops.<name>_unsound` proved. Exit 1, saying which, if not.
    python3 frames/listed.py [NAME ...]     (NAME: added to TERM_OPS, for the red case)"""
import os
import re
import sys

home = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, home)
from reader import TERM_OPS          # noqa: E402
from exchange import CODEC_ONLY      # noqa: E402

text = open(os.path.join(home, "Sound.lean"), encoding="utf-8").read()
block = re.search(r"^structure Sound .*? where\n(.*?)\n\n", text, re.S | re.M).group(1)
fields = set(re.findall(r"^  «?(\w+)»? :", block, re.M))
unsound = set(re.findall(r"^theorem Ops\.(\w+)_unsound", text, re.M))

ops = set(TERM_OPS) | set(sys.argv[1:])
wrong = sorted(o for o in ops - set(CODEC_ONLY) if o not in fields)
wrong += sorted(o + " (codec only)" for o in CODEC_ONLY if o not in unsound)
if wrong:
    sys.exit("listed: FAIL: not proved sound in Sound.lean: " + ", ".join(wrong))
print("listed: %d operations an end may call, each a field of Network.Sound; %d a codec's alone, each proved unsound"
      % (len(ops - set(CODEC_ONLY)), len(CODEC_ONLY)))
