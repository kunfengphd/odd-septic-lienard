"""Floating-point stress test of Proposition 8.2. This is not a certificate.

Start from a turning point, shoot the mechanical ODE in both time
directions and locate the two axis crossings. No Lean output, Taylor
arc, or shooting formula for S is used. Units are micrometres and mm/s.
Model A is decoupled and unforced. No comparison is made with the
critical speed of a forced system. Run with Python 3 and no packages.
"""
from math import pi

def axis(r, dt, eps):
    def acc(x, v):
        z = x*x
        p = ((7*z-5*6.890625)*z+3*10.954931640625)*z+0.05
        return -x-eps*p*v

    def advance(x, v, h):
        j = acc(x, v)
        u = v+h*j/2
        k = acc(x+h*v/2, u)
        w = v+h*k/2
        l = acc(x+h*u/2, w)
        t = v+h*l
        m = acc(x+h*w, t)
        return x+h*(v+2*u+2*w+t)/6, v+h*(j+2*k+2*l+m)/6

    x, v = r, 0.
    for _ in range(int(5/abs(dt))):
        X, V = advance(x, v, dt)
        if X <= 0:
            left, right = 0., 1.
            for _ in range(45):
                mid = (left+right)/2
                if advance(x, v, dt*mid)[0] > 0:
                    left = mid
                else:
                    right = mid
            x, v = advance(x, v, dt*(left+right)/2)
            if abs(x)>1e-11 or dt*v >= 0:
                raise ArithmeticError('crossing')
            return abs(v)
        x, v = X, V
    raise ArithmeticError('axis not reached')

def cycle(step, eps):
    def gap(r):
        return axis(r, -step, eps)-axis(r, step, eps)
    lo, hi = 1.75, 1.88
    if not gap(lo)>0>gap(hi):
        raise ArithmeticError('inner-cycle sign bracket')
    for _ in range(38):
        mid = (lo+hi)/2
        if gap(mid)>0:
            lo = mid
        else:
            hi = mid
    r = (lo+hi)/2
    alpha = axis(r, -step, eps)
    if abs(gap(r))>1e-9:
        raise ArithmeticError('unmatched crossings')
    return 20*r, 2*pi*r, 2*pi*alpha

if __name__ == '__main__':
    print('Exploratory RK4 for decoupled A. No rigorous error bounds.')
    print('eps       dt         Q_um        omegaQ_mm/s  J_mm/s       difference_mm/s')
    for eps in (0.015, 0.0075, 0.00375):
        previous = None
        for n in (128, 256, 512):
            q, lin, j = cycle(1/n, eps)
            print(f'{eps:<10g}{1/n:<11g}{q:<12.7f}{lin:<13.8f}{j:<13.8f}{j-lin:.9f}')
            if j<=lin or (previous and max(abs(x-y) for x,y in zip(previous,(q,lin,j)))>1e-6):
                raise ArithmeticError('trend or mesh discrepancy')
            previous = q,lin,j
    zero = abs(axis(1.8,-1/512,0)-1.8)
    if zero>1e-10:
        raise ArithmeticError('undamped control')
    print(f'Undamped control, intercept error {zero:.2g}')
