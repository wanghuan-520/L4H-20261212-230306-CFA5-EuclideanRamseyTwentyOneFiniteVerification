import RamseyGapRepresentatives

private def compactRow16Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 7 0
]

private theorem compactRow16Part0Valid : compactGapChunkValid ramseyRepresentatives 16 0 compactRow16Part0 = true := by
  decide +kernel

private def compactRow16Part32 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0
]

private theorem compactRow16Part32Valid : compactGapChunkValid ramseyRepresentatives 16 32 compactRow16Part32 = true := by
  decide +kernel

private def compactRow16Part64 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0
]

private theorem compactRow16Part64Valid : compactGapChunkValid ramseyRepresentatives 16 64 compactRow16Part64 = true := by
  decide +kernel

def ramseyCompactGapRow16 : List CompactGapCertificate :=
  compactRow16Part0 ++ compactRow16Part32 ++ compactRow16Part64

theorem ramseyCompactGapRow16Valid : compactGapRowValid ramseyRepresentatives 16 ramseyCompactGapRow16 = true := by
  unfold ramseyCompactGapRow16
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow16Part0Valid ?_
  refine compactGapChunk_append compactRow16Part32Valid ?_
  exact compactRow16Part64Valid
