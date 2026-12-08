"""Derive the boundary inequality for the square-root three-point profile."""

import sympy as sp

u, v, w = sp.symbols("u v w")
sin_t = 2*u/(1+u*u)
cos_t = (1-u*u)/(1+u*u)
z = v*(1-u)/(1+u)
sin_x = 2*z/(1+z*z)
cos_x = (1-z*z)/(1+z*z)
a = sin_t*cos_x + cos_t*sin_x
b = cos_t*cos_x - sin_t*sin_x
f = cos_t*a - (cos_t*a)**2 - (sin_t*b)**2
f -= sin_t*(1-2*sin_t*cos_t)*b
f = sp.cancel(f)
numerator, denominator = sp.fraction(f)
polynomial = sp.Poly(numerator, v)
degree = polynomial.degree()
positive_basis = sum(
    coefficient * w**power * (1+w)**(degree-power)
    for (power,), coefficient in polynomial.terms()
)
coefficients = sp.Poly(positive_basis, w)
p1 = sp.cancel(coefficients.nth(1) / (2*(1-u)*(1+u)**3))
p2 = sp.cancel(coefficients.nth(2) / (2*(1-u)*(1+u)**2*(1+u*u)))
p3 = sp.cancel(coefficients.nth(3) / (8*u*(1-u)*(1+u)*(1+u*u)**2))
assert sp.cancel(coefficients.nth(4) - 8*u*u*(1-u)*(1+u)*(1+u*u)**4) == 0
discriminant_margin = sp.cancel(((1+u)*(1+u*u)*p2 - p3**2) / u)


def positive_on(polynomial, lower, upper):
    """Certify using exact positive coefficients under x=w/(1+w)."""
    shape = sp.Poly(polynomial, u)
    degree = shape.degree()
    transformed = sp.Poly(sum(
        coefficient * (lower + upper*w)**power * (1+w)**(degree-power)
        for (power,), coefficient in shape.terms()
    ), w)
    return all(transformed.nth(j) > 0 for j in range(degree+1))


split = sp.Rational(17, 100)
limit = sp.Rational(5, 12)
for polynomial in (p1, p2):
    for j in range(16):
        assert positive_on(polynomial, j*limit/16, (j+1)*limit/16)
assert positive_on(p3, split, limit)
for j in range(8):
    assert positive_on(discriminant_margin, j*split/8, (j+1)*split/8)
print("Square-root three-point boundary polynomial certified.")
