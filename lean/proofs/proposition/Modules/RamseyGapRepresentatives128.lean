import RamseyGapRepresentatives124

def ramseyRepresentatives128 : List GapRepresentative := [
  ⟨49, 9, 56, 5, 8, 9, 0⟩,
  ⟨49, 59, 11, 1, 0, 5, 2⟩,
  ⟨49, 72, 12, 1, 3, 8, 2⟩,
  ⟨49, 78, 12, 1, 9, 11, 0⟩
]

theorem ramseyRepresentatives128Valid : ramseyRepresentatives128.all GapRepresentative.valid = true := by
  decide +kernel
