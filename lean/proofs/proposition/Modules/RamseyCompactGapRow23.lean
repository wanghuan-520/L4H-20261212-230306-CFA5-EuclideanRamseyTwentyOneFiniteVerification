import RamseyGapRepresentatives

private def compactRow23Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .byReference 9 2 18,
  .byReference 97 20 19,
  .byReference 203 45 20,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 11 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0
]

private theorem compactRow23Part0Valid : compactGapChunkValid ramseyRepresentatives 23 0 compactRow23Part0 = true := by
  decide +kernel

private def compactRow23Part32 : List CompactGapCertificate := [
  .rejected 0 2 1,
  .rejected 1 2 0,
  .byReference 24 5 21,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 7 10 1,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 0 2 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0
]

private theorem compactRow23Part32Valid : compactGapChunkValid ramseyRepresentatives 23 32 compactRow23Part32 = true := by
  decide +kernel

private def compactRow23Part64 : List CompactGapCertificate := [
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 7 10 2,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .byReference 24 5 21,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 9 10 0
]

private theorem compactRow23Part64Valid : compactGapChunkValid ramseyRepresentatives 23 64 compactRow23Part64 = true := by
  decide +kernel

private def compactRow23Part96 : List CompactGapCertificate := [
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .byReference 203 45 20,
  .byReference 97 20 19,
  .byReference 9 2 18,
  .rejected 7 8 0
]

private theorem compactRow23Part96Valid : compactGapChunkValid ramseyRepresentatives 23 96 compactRow23Part96 = true := by
  decide +kernel

def ramseyCompactGapRow23 : List CompactGapCertificate :=
  compactRow23Part0 ++ compactRow23Part32 ++ compactRow23Part64 ++ compactRow23Part96

theorem ramseyCompactGapRow23Valid : compactGapRowValid ramseyRepresentatives 23 ramseyCompactGapRow23 = true := by
  unfold ramseyCompactGapRow23
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow23Part0Valid ?_
  refine compactGapChunk_append compactRow23Part32Valid ?_
  refine compactGapChunk_append compactRow23Part64Valid ?_
  exact compactRow23Part96Valid
