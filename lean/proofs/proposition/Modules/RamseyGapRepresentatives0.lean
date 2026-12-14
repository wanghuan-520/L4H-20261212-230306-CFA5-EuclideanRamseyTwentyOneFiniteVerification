import RamseyCompactGapCheck

def ramseyRepresentatives0 : List GapRepresentative := [
  ⟨9, 1, 2, 1, 0, 3, 1⟩,
  ⟨13, 1, 3, 1, 9, 11, 0⟩,
  ⟨13, 5, 3, 1, 0, 1, 0⟩,
  ⟨13, 21, 14, 5, 7, 8, 0⟩
]

theorem ramseyRepresentatives0Valid : ramseyRepresentatives0.all GapRepresentative.valid = true := by
  decide +kernel
