import RamseyGapRepresentatives100

def ramseyRepresentatives104 : List GapRepresentative := [
  ⟨45, 8, 49, 5, 0, 18, 17⟩,
  ⟨45, 17, 11, 1, 9, 10, 0⟩,
  ⟨45, 52, 384, 35, 2, 9, 2⟩,
  ⟨45, 53, 54, 5, 6, 7, 0⟩
]

theorem ramseyRepresentatives104Valid : ramseyRepresentatives104.all GapRepresentative.valid = true := by
  decide +kernel
