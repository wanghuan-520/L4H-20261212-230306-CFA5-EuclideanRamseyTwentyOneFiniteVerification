import RamseyGapRepresentatives164

def ramseyRepresentatives168 : List GapRepresentative := [
  ⟨55, 7, 233, 20, 1, 5, 3⟩,
  ⟨55, 8, 61, 5, 9, 11, 1⟩,
  ⟨55, 9, 59, 5, 9, 11, 1⟩,
  ⟨55, 21, 13, 1, 8, 9, 0⟩
]

theorem ramseyRepresentatives168Valid : ramseyRepresentatives168.all GapRepresentative.valid = true := by
  decide +kernel
