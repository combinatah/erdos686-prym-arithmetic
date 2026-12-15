"""Check that independently invalidated witnesses are rejected."""
import subprocess
import sys

generator, replay = sys.argv[1:3]
probe = subprocess.check_output([generator, "9", "9", "2", "dump"], text=True)
def accepted(text):
    return subprocess.run([replay, "9", "9", "2"], input=text, text=True,
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode == 0
if not accepted(probe):
    raise ArithmeticError("valid stream failed")
c,ok = probe.splitlines()
v = c.split()
def mutate(a, b, patch):
    return ' '.join(v[:a]+patch+v[b:])+'\n'+ok+'\n'
bad = [
    mutate(1,2,["11"]),
    mutate(2,3,[format(int(v[2],16)+8,'x')]),
    mutate(3,6,v[6:9]),
    mutate(3,6,["0","0","0"]),
    mutate(5,6,[format(int(v[5],16)+2,'x')]),
    mutate(9,12,[format(2*int(x,16),'x') for x in v[9:12]]),
    mutate(7,8,['1'+'0'*5500]),
    c+'\n', probe+probe, probe+'x\n'
]
for index, text in enumerate(bad):
    if accepted(text):
        raise ArithmeticError("invalid control accepted: "+str(index))
print("Replay controls: one valid basis accepted and", len(bad), "altered streams rejected")
