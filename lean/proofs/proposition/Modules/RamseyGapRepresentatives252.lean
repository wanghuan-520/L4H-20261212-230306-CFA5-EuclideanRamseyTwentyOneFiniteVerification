import RamseyGapRepresentatives248

def ramseyRepresentatives252 : List GapRepresentative := [
  ⟨64, 103, 72, 5, 1, 11, 9⟩,
  ⟨65, 6, 183, 14, 0, 14, 5⟩,
  ⟨65, 7, 15, 1, 9, 11, 1⟩,
  ⟨65, 8, 101, 7, 1, 15, 6⟩
]

theorem ramseyRepresentatives252Valid : ramseyRepresentatives252.all GapRepresentative.valid = true := by
  decide +kernel
