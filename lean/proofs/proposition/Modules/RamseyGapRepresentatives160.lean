import RamseyGapRepresentatives156

def ramseyRepresentatives160 : List GapRepresentative := [
  ⟨53, 128, 121, 10, 2, 12, 1⟩,
  ⟨53, 129, 63, 5, 9, 11, 0⟩,
  ⟨54, 5, 186, 17, 0, 17, 9⟩,
  ⟨54, 7, 57, 5, 1, 5, 3⟩
]

theorem ramseyRepresentatives160Valid : ramseyRepresentatives160.all GapRepresentative.valid = true := by
  decide +kernel
