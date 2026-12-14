import RamseyGapRepresentatives84

def ramseyRepresentatives88 : List GapRepresentative := [
  ⟨41, 47, 334, 35, 3, 10, 2⟩,
  ⟨41, 66, 46, 5, 1, 11, 9⟩,
  ⟨41, 99, 47, 5, 2, 12, 1⟩,
  ⟨42, 5, 10, 1, 0, 6, 2⟩
]

theorem ramseyRepresentatives88Valid : ramseyRepresentatives88.all GapRepresentative.valid = true := by
  decide +kernel
