import RamseyGapRepresentatives44

def ramseyRepresentatives48 : List GapRepresentative := [
  ⟨33, 49, 39, 5, 8, 9, 0⟩,
  ⟨33, 53, 38, 5, 7, 10, 1⟩,
  ⟨34, 3, 13, 2, 5, 7, 1⟩,
  ⟨34, 5, 8, 1, 9, 11, 1⟩
]

theorem ramseyRepresentatives48Valid : ramseyRepresentatives48.all GapRepresentative.valid = true := by
  decide +kernel
