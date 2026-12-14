import RamseyGapRepresentatives48

def ramseyRepresentatives52 : List GapRepresentative := [
  ⟨34, 13, 8, 1, 8, 9, 0⟩,
  ⟨34, 39, 278, 35, 3, 10, 2⟩,
  ⟨34, 41, 8, 1, 9, 11, 0⟩,
  ⟨34, 55, 8, 1, 0, 4, 1⟩
]

theorem ramseyRepresentatives52Valid : ramseyRepresentatives52.all GapRepresentative.valid = true := by
  decide +kernel
