import RamseyCompactGapRow9
import RamseyCompactGapRow10
import RamseyCompactGapRow11
import RamseyCompactGapRow12
import RamseyCompactGapRow13
import RamseyCompactGapRow14
import RamseyCompactGapRow15
import RamseyCompactGapRow16
import RamseyCompactGapRow17
import RamseyCompactGapRow18
import RamseyCompactGapRow19
import RamseyCompactGapRow20
import RamseyCompactGapRow21
import RamseyCompactGapRow22
import RamseyCompactGapRow23
import RamseyCompactGapRow24
import RamseyCompactGapRow25
import RamseyCompactGapRow26
import RamseyCompactGapRow27
import RamseyCompactGapRow28
import RamseyCompactGapRow29
import RamseyCompactGapRow30
import RamseyCompactGapRow31
import RamseyCompactGapRow32
import RamseyCompactGapRow33
import RamseyCompactGapRow34
import RamseyCompactGapRow35
import RamseyCompactGapRow36
import RamseyCompactGapRow37
import RamseyCompactGapRow38
import RamseyCompactGapRow39
import RamseyCompactGapRow40
import RamseyCompactGapRow41
import RamseyCompactGapRow42
import RamseyCompactGapRow43
import RamseyCompactGapRow44
import RamseyCompactGapRow45
import RamseyCompactGapRow46
import RamseyCompactGapRow47
import RamseyCompactGapRow48
import RamseyCompactGapRow49
import RamseyCompactGapRow50
import RamseyCompactGapRow51
import RamseyCompactGapRow52
import RamseyCompactGapRow53
import RamseyCompactGapRow54
import RamseyCompactGapRow55
import RamseyCompactGapRow56
import RamseyCompactGapRow57
import RamseyCompactGapRow58
import RamseyCompactGapRow59
import RamseyCompactGapRow60
import RamseyCompactGapRow61
import RamseyCompactGapRow62
import RamseyCompactGapRow63
import RamseyCompactGapRow64
import RamseyCompactGapRow65

def ramseyCompactGapRows : ℕ → List CompactGapCertificate
  | 9 => ramseyCompactGapRow9
  | 10 => ramseyCompactGapRow10
  | 11 => ramseyCompactGapRow11
  | 12 => ramseyCompactGapRow12
  | 13 => ramseyCompactGapRow13
  | 14 => ramseyCompactGapRow14
  | 15 => ramseyCompactGapRow15
  | 16 => ramseyCompactGapRow16
  | 17 => ramseyCompactGapRow17
  | 18 => ramseyCompactGapRow18
  | 19 => ramseyCompactGapRow19
  | 20 => ramseyCompactGapRow20
  | 21 => ramseyCompactGapRow21
  | 22 => ramseyCompactGapRow22
  | 23 => ramseyCompactGapRow23
  | 24 => ramseyCompactGapRow24
  | 25 => ramseyCompactGapRow25
  | 26 => ramseyCompactGapRow26
  | 27 => ramseyCompactGapRow27
  | 28 => ramseyCompactGapRow28
  | 29 => ramseyCompactGapRow29
  | 30 => ramseyCompactGapRow30
  | 31 => ramseyCompactGapRow31
  | 32 => ramseyCompactGapRow32
  | 33 => ramseyCompactGapRow33
  | 34 => ramseyCompactGapRow34
  | 35 => ramseyCompactGapRow35
  | 36 => ramseyCompactGapRow36
  | 37 => ramseyCompactGapRow37
  | 38 => ramseyCompactGapRow38
  | 39 => ramseyCompactGapRow39
  | 40 => ramseyCompactGapRow40
  | 41 => ramseyCompactGapRow41
  | 42 => ramseyCompactGapRow42
  | 43 => ramseyCompactGapRow43
  | 44 => ramseyCompactGapRow44
  | 45 => ramseyCompactGapRow45
  | 46 => ramseyCompactGapRow46
  | 47 => ramseyCompactGapRow47
  | 48 => ramseyCompactGapRow48
  | 49 => ramseyCompactGapRow49
  | 50 => ramseyCompactGapRow50
  | 51 => ramseyCompactGapRow51
  | 52 => ramseyCompactGapRow52
  | 53 => ramseyCompactGapRow53
  | 54 => ramseyCompactGapRow54
  | 55 => ramseyCompactGapRow55
  | 56 => ramseyCompactGapRow56
  | 57 => ramseyCompactGapRow57
  | 58 => ramseyCompactGapRow58
  | 59 => ramseyCompactGapRow59
  | 60 => ramseyCompactGapRow60
  | 61 => ramseyCompactGapRow61
  | 62 => ramseyCompactGapRow62
  | 63 => ramseyCompactGapRow63
  | 64 => ramseyCompactGapRow64
  | 65 => ramseyCompactGapRow65
  | _ => []

theorem ramseyCompactGapRows_valid (p : ℕ) (hp : 9 ≤ p) (hp' : p ≤ 65) :
    compactGapRowValid ramseyRepresentatives p (ramseyCompactGapRows p) = true := by
  interval_cases p
  · exact ramseyCompactGapRow9Valid
  · exact ramseyCompactGapRow10Valid
  · exact ramseyCompactGapRow11Valid
  · exact ramseyCompactGapRow12Valid
  · exact ramseyCompactGapRow13Valid
  · exact ramseyCompactGapRow14Valid
  · exact ramseyCompactGapRow15Valid
  · exact ramseyCompactGapRow16Valid
  · exact ramseyCompactGapRow17Valid
  · exact ramseyCompactGapRow18Valid
  · exact ramseyCompactGapRow19Valid
  · exact ramseyCompactGapRow20Valid
  · exact ramseyCompactGapRow21Valid
  · exact ramseyCompactGapRow22Valid
  · exact ramseyCompactGapRow23Valid
  · exact ramseyCompactGapRow24Valid
  · exact ramseyCompactGapRow25Valid
  · exact ramseyCompactGapRow26Valid
  · exact ramseyCompactGapRow27Valid
  · exact ramseyCompactGapRow28Valid
  · exact ramseyCompactGapRow29Valid
  · exact ramseyCompactGapRow30Valid
  · exact ramseyCompactGapRow31Valid
  · exact ramseyCompactGapRow32Valid
  · exact ramseyCompactGapRow33Valid
  · exact ramseyCompactGapRow34Valid
  · exact ramseyCompactGapRow35Valid
  · exact ramseyCompactGapRow36Valid
  · exact ramseyCompactGapRow37Valid
  · exact ramseyCompactGapRow38Valid
  · exact ramseyCompactGapRow39Valid
  · exact ramseyCompactGapRow40Valid
  · exact ramseyCompactGapRow41Valid
  · exact ramseyCompactGapRow42Valid
  · exact ramseyCompactGapRow43Valid
  · exact ramseyCompactGapRow44Valid
  · exact ramseyCompactGapRow45Valid
  · exact ramseyCompactGapRow46Valid
  · exact ramseyCompactGapRow47Valid
  · exact ramseyCompactGapRow48Valid
  · exact ramseyCompactGapRow49Valid
  · exact ramseyCompactGapRow50Valid
  · exact ramseyCompactGapRow51Valid
  · exact ramseyCompactGapRow52Valid
  · exact ramseyCompactGapRow53Valid
  · exact ramseyCompactGapRow54Valid
  · exact ramseyCompactGapRow55Valid
  · exact ramseyCompactGapRow56Valid
  · exact ramseyCompactGapRow57Valid
  · exact ramseyCompactGapRow58Valid
  · exact ramseyCompactGapRow59Valid
  · exact ramseyCompactGapRow60Valid
  · exact ramseyCompactGapRow61Valid
  · exact ramseyCompactGapRow62Valid
  · exact ramseyCompactGapRow63Valid
  · exact ramseyCompactGapRow64Valid
  · exact ramseyCompactGapRow65Valid
