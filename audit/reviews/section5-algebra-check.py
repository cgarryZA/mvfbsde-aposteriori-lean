"""Check the scalar Riccati identities used in the Section 5 review.

Run with Python and SymPy. These checks are symbolic algebra, not Lean proofs.
"""
import sympy as s

E, c, r, g, B, p, q = s.symbols("E c r g B p q", nonzero=True)
eta = -c*r*(c*r-g-(c*r+g)*E)/(c*r-g+(c*r+g)*E)
assert s.cancel(-2*r*E*s.diff(eta,E)-(eta**2/c-c*r**2)) == 0
assert s.cancel(eta.subs(E,1)-g) == 0

C = -p*q/B
eta_bar = (-C*(E-1)-g*(p*E-q))/(q*E-p-g*B*(E-1))
assert s.cancel(-(p-q)*E*s.diff(eta_bar,E)
                -(B*eta_bar**2-(p+q)*eta_bar-C)) == 0
assert s.cancel(eta_bar.subs(E,1)-g) == 0

Q = s.symbols("Q")
gamma = 1/(r**2-1)
a_plus = 2*gamma*(r-1)
a_minus = -2*gamma*(r+1)
a = (a_plus-Q*a_minus)/(1-Q)
assert s.cancel(2*r*Q*s.diff(a,Q)-(2*a+a**2/(2*gamma)-2)) == 0
assert s.cancel(a.subs(Q,(2-a_plus)/(2-a_minus))-2) == 0
print("Verified: both LQ Riccati equations, their terminal values,")
print("the Cucker-Smale Riccati equation and its terminal value.")
