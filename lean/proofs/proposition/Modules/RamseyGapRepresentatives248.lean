import RamseyGapRepresentatives244

def ramseyRepresentatives248 : List GapRepresentative := [
  ⟨64, 11, 188, 15, 1, 7, 4⟩,
  ⟨64, 77, 205, 14, 0, 14, 1⟩,
  ⟨64, 95, 15, 1, 8, 9, 0⟩,
  ⟨64, 102, 15, 1, 9, 11, 0⟩
]

theorem ramseyRepresentatives248Valid : ramseyRepresentatives248.all GapRepresentative.valid = true := by
  decide +kernel
