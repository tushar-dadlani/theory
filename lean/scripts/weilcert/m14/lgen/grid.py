import math, sys
target = float(sys.argv[1]) if len(sys.argv) > 1 else 0.2
s = 4096; X = 3*s
pts = [0]
while pts[-1] < X:
    x = pts[-1]/s
    A = 0.5 + math.pi*math.exp(x + 0.01)*1.02
    w = 2*target/A
    n = max(1, int(w*s))
    pts.append(min(X, pts[-1] + n))
print(len(pts)-1)
open(f"grid_{target}.txt","w").write(" ".join(map(str,pts)))
