import RamseyGapRepresentatives204

def ramseyRepresentatives208 : List GapRepresentative := [
  ⟨60, 7, 14, 1, 6, 8, 1⟩,
  ⟨60, 11, 69, 5, 8, 9, 0⟩,
  ⟨60, 23, 14, 1, 8, 9, 0⟩,
  ⟨60, 89, 69, 5, 8, 9, 0⟩
]

theorem ramseyRepresentatives208Valid : ramseyRepresentatives208.all GapRepresentative.valid = true := by
  decide +kernel
