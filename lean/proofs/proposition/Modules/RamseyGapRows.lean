import RamseyGapRow9
import RamseyGapRow10
import RamseyGapRow11
import RamseyGapRow12
import RamseyGapRow13
import RamseyGapRow14
import RamseyGapRow15
import RamseyGapRow16
import RamseyGapRow17
import RamseyGapRow18
import RamseyGapRow19
import RamseyGapRow20
import RamseyGapRow21
import RamseyGapRow22
import RamseyGapRow23
import RamseyGapRow24
import RamseyGapRow25
import RamseyGapRow26
import RamseyGapRow27
import RamseyGapRow28
import RamseyGapRow29
import RamseyGapRow30
import RamseyGapRow31
import RamseyGapRow32
import RamseyGapRow33
import RamseyGapRow34
import RamseyGapRow35
import RamseyGapRow36
import RamseyGapRow37
import RamseyGapRow38
import RamseyGapRow39
import RamseyGapRow40
import RamseyGapRow41
import RamseyGapRow42
import RamseyGapRow43
import RamseyGapRow44
import RamseyGapRow45
import RamseyGapRow46
import RamseyGapRow47
import RamseyGapRow48
import RamseyGapRow49
import RamseyGapRow50
import RamseyGapRow51
import RamseyGapRow52
import RamseyGapRow53
import RamseyGapRow54
import RamseyGapRow55
import RamseyGapRow56
import RamseyGapRow57
import RamseyGapRow58
import RamseyGapRow59
import RamseyGapRow60
import RamseyGapRow61
import RamseyGapRow62
import RamseyGapRow63
import RamseyGapRow64
import RamseyGapRow65

def ramseyGapRows : ℕ → List GapCertificate
  | 9 => ramseyGapRow9
  | 10 => ramseyGapRow10
  | 11 => ramseyGapRow11
  | 12 => ramseyGapRow12
  | 13 => ramseyGapRow13
  | 14 => ramseyGapRow14
  | 15 => ramseyGapRow15
  | 16 => ramseyGapRow16
  | 17 => ramseyGapRow17
  | 18 => ramseyGapRow18
  | 19 => ramseyGapRow19
  | 20 => ramseyGapRow20
  | 21 => ramseyGapRow21
  | 22 => ramseyGapRow22
  | 23 => ramseyGapRow23
  | 24 => ramseyGapRow24
  | 25 => ramseyGapRow25
  | 26 => ramseyGapRow26
  | 27 => ramseyGapRow27
  | 28 => ramseyGapRow28
  | 29 => ramseyGapRow29
  | 30 => ramseyGapRow30
  | 31 => ramseyGapRow31
  | 32 => ramseyGapRow32
  | 33 => ramseyGapRow33
  | 34 => ramseyGapRow34
  | 35 => ramseyGapRow35
  | 36 => ramseyGapRow36
  | 37 => ramseyGapRow37
  | 38 => ramseyGapRow38
  | 39 => ramseyGapRow39
  | 40 => ramseyGapRow40
  | 41 => ramseyGapRow41
  | 42 => ramseyGapRow42
  | 43 => ramseyGapRow43
  | 44 => ramseyGapRow44
  | 45 => ramseyGapRow45
  | 46 => ramseyGapRow46
  | 47 => ramseyGapRow47
  | 48 => ramseyGapRow48
  | 49 => ramseyGapRow49
  | 50 => ramseyGapRow50
  | 51 => ramseyGapRow51
  | 52 => ramseyGapRow52
  | 53 => ramseyGapRow53
  | 54 => ramseyGapRow54
  | 55 => ramseyGapRow55
  | 56 => ramseyGapRow56
  | 57 => ramseyGapRow57
  | 58 => ramseyGapRow58
  | 59 => ramseyGapRow59
  | 60 => ramseyGapRow60
  | 61 => ramseyGapRow61
  | 62 => ramseyGapRow62
  | 63 => ramseyGapRow63
  | 64 => ramseyGapRow64
  | 65 => ramseyGapRow65
  | _ => []

theorem ramseyGapRows_valid (p : ℕ) (hp : 9 ≤ p) (hp' : p ≤ 65) :
    gapRowValid p (ramseyGapRows p) = true := by
  interval_cases p
  · exact ramseyGapRow9Valid
  · exact ramseyGapRow10Valid
  · exact ramseyGapRow11Valid
  · exact ramseyGapRow12Valid
  · exact ramseyGapRow13Valid
  · exact ramseyGapRow14Valid
  · exact ramseyGapRow15Valid
  · exact ramseyGapRow16Valid
  · exact ramseyGapRow17Valid
  · exact ramseyGapRow18Valid
  · exact ramseyGapRow19Valid
  · exact ramseyGapRow20Valid
  · exact ramseyGapRow21Valid
  · exact ramseyGapRow22Valid
  · exact ramseyGapRow23Valid
  · exact ramseyGapRow24Valid
  · exact ramseyGapRow25Valid
  · exact ramseyGapRow26Valid
  · exact ramseyGapRow27Valid
  · exact ramseyGapRow28Valid
  · exact ramseyGapRow29Valid
  · exact ramseyGapRow30Valid
  · exact ramseyGapRow31Valid
  · exact ramseyGapRow32Valid
  · exact ramseyGapRow33Valid
  · exact ramseyGapRow34Valid
  · exact ramseyGapRow35Valid
  · exact ramseyGapRow36Valid
  · exact ramseyGapRow37Valid
  · exact ramseyGapRow38Valid
  · exact ramseyGapRow39Valid
  · exact ramseyGapRow40Valid
  · exact ramseyGapRow41Valid
  · exact ramseyGapRow42Valid
  · exact ramseyGapRow43Valid
  · exact ramseyGapRow44Valid
  · exact ramseyGapRow45Valid
  · exact ramseyGapRow46Valid
  · exact ramseyGapRow47Valid
  · exact ramseyGapRow48Valid
  · exact ramseyGapRow49Valid
  · exact ramseyGapRow50Valid
  · exact ramseyGapRow51Valid
  · exact ramseyGapRow52Valid
  · exact ramseyGapRow53Valid
  · exact ramseyGapRow54Valid
  · exact ramseyGapRow55Valid
  · exact ramseyGapRow56Valid
  · exact ramseyGapRow57Valid
  · exact ramseyGapRow58Valid
  · exact ramseyGapRow59Valid
  · exact ramseyGapRow60Valid
  · exact ramseyGapRow61Valid
  · exact ramseyGapRow62Valid
  · exact ramseyGapRow63Valid
  · exact ramseyGapRow64Valid
  · exact ramseyGapRow65Valid
