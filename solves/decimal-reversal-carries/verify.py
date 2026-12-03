"""Independent decimal long multiplication of asymmetric block lifts."""
def reverse(x):
    return int(str(x)[::-1])

def raw_coefficients(a, b):
    da = list(map(int, str(a)[::-1]))
    db = list(map(int, str(b)[::-1]))
    out = [0]*(len(da)+len(db)-1)
    for i, x in enumerate(da):
        for j, y in enumerate(db):
            out[i+j] += x*y
    return out

def main():
    b = 858088
    for gap in range(7, 120):
        for offset in range(1, 8):
            a = 7*(10**(2*gap+offset)+10**gap+1)
            assert a % 10 == 7 and b % 10 == 8
            assert a != reverse(a) and b != reverse(b)
            assert reverse(a*b) == reverse(a)*reverse(b)
            assert raw_coefficients(a,b)[0] == 56
    for k in range(161):
        a = 7 + 10**(k+8)*70000007
        assert a > k and reverse(a) != a and reverse(b) != b
        assert reverse(a*b) == reverse(a)*reverse(b)
        assert raw_coefficients(a,b)[0] == 56 and (a*b)%10 == 6
    print("791 variable-gap and 161 fixed-upper-gap families checked from literal decimal digits.")

if __name__ == "__main__":
    main()
