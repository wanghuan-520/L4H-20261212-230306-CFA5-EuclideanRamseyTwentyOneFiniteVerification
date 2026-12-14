import RamseyGapRepresentatives200

def ramseyRepresentatives204 : List GapRepresentative := [
  ⟨59, 87, 183, 14, 1, 15, 8⟩,
  ⟨59, 94, 14, 1, 9, 11, 0⟩,
  ⟨59, 95, 66, 5, 1, 11, 9⟩,
  ⟨59, 121, 69, 5, 8, 9, 0⟩
]

theorem ramseyRepresentatives204Valid : ramseyRepresentatives204.all GapRepresentative.valid = true := by
  decide +kernel
