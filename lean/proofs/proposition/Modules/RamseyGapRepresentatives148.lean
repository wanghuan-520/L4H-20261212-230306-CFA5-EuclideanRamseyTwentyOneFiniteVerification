import RamseyGapRepresentatives144

def ramseyRepresentatives148 : List GapRepresentative := [
  ⟨53, 4, 13, 1, 9, 11, 0⟩,
  ⟨53, 5, 192, 17, 0, 17, 9⟩,
  ⟨53, 6, 12, 1, 6, 8, 1⟩,
  ⟨53, 7, 56, 5, 7, 9, 1⟩
]

theorem ramseyRepresentatives148Valid : ramseyRepresentatives148.all GapRepresentative.valid = true := by
  decide +kernel
