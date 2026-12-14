import RamseyGapRepresentatives152

def ramseyRepresentatives156 : List GapRepresentative := [
  ⟨53, 64, 13, 1, 9, 11, 0⟩,
  ⟨53, 78, 87, 7, 2, 16, 6⟩,
  ⟨53, 85, 62, 5, 1, 11, 9⟩,
  ⟨53, 127, 839, 65, 1, 14, 5⟩
]

theorem ramseyRepresentatives156Valid : ramseyRepresentatives156.all GapRepresentative.valid = true := by
  decide +kernel
