import RamseyGapRepresentatives

private def compactRow22Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .byReference 30 7 16,
  .byReference 24 5 17,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 3 5 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 5 7 0,
  .rejected 1 3 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 1 3 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 6 8 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 6 8 0
]

private theorem compactRow22Part0Valid : compactGapChunkValid ramseyRepresentatives 22 0 compactRow22Part0 = true := by
  decide +kernel

private def compactRow22Part32 : List CompactGapCertificate := [
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 2 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 2 4 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 2 9 2,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 8 10 1,
  .rejected 2 9 5,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 1 0
]

private theorem compactRow22Part32Valid : compactGapChunkValid ramseyRepresentatives 22 32 compactRow22Part32 = true := by
  decide +kernel

private def compactRow22Part64 : List CompactGapCertificate := [
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 2 4 1,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 6 8 1,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 8 9 0
]

private theorem compactRow22Part64Valid : compactGapChunkValid ramseyRepresentatives 22 64 compactRow22Part64 = true := by
  decide +kernel

private def compactRow22Part96 : List CompactGapCertificate := [
  .rejected 1 3 1,
  .rejected 5 7 1,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .byReference 24 5 17,
  .byReference 30 7 16,
  .rejected 7 8 0
]

private theorem compactRow22Part96Valid : compactGapChunkValid ramseyRepresentatives 22 96 compactRow22Part96 = true := by
  decide +kernel

def ramseyCompactGapRow22 : List CompactGapCertificate :=
  compactRow22Part0 ++ compactRow22Part32 ++ compactRow22Part64 ++ compactRow22Part96

theorem ramseyCompactGapRow22Valid : compactGapRowValid ramseyRepresentatives 22 ramseyCompactGapRow22 = true := by
  unfold ramseyCompactGapRow22
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow22Part0Valid ?_
  refine compactGapChunk_append compactRow22Part32Valid ?_
  refine compactGapChunk_append compactRow22Part64Valid ?_
  exact compactRow22Part96Valid
