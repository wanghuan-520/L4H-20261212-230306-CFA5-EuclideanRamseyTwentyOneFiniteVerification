import RamseyGapRepresentatives

private def compactRow24Part0 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .byReference 5 1 22,
  .rejected 0 7 5,
  .byReference 24 5 9,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 2 3 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 7 9 0
]

private theorem compactRow24Part0Valid : compactGapChunkValid ramseyRepresentatives 24 0 compactRow24Part0 = true := by
  decide +kernel

private def compactRow24Part32 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 5 8 1,
  .rejected 0 2 1,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 6 8 1,
  .rejected 4 5 0
]

private theorem compactRow24Part32Valid : compactGapChunkValid ramseyRepresentatives 24 32 compactRow24Part32 = true := by
  decide +kernel

private def compactRow24Part64 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 5 8 2,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 2 0
]

private theorem compactRow24Part64Valid : compactGapChunkValid ramseyRepresentatives 24 64 compactRow24Part64 = true := by
  decide +kernel

private def compactRow24Part96 : List CompactGapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 2 3 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .byReference 24 5 9,
  .rejected 0 7 2,
  .byReference 5 1 22,
  .rejected 6 7 0
]

private theorem compactRow24Part96Valid : compactGapChunkValid ramseyRepresentatives 24 96 compactRow24Part96 = true := by
  decide +kernel

def ramseyCompactGapRow24 : List CompactGapCertificate :=
  compactRow24Part0 ++ compactRow24Part32 ++ compactRow24Part64 ++ compactRow24Part96

theorem ramseyCompactGapRow24Valid : compactGapRowValid ramseyRepresentatives 24 ramseyCompactGapRow24 = true := by
  unfold ramseyCompactGapRow24
  try simp only [List.append_assoc]
  apply compactGapRow_of_chunk rfl
  refine compactGapChunk_append compactRow24Part0Valid ?_
  refine compactGapChunk_append compactRow24Part32Valid ?_
  refine compactGapChunk_append compactRow24Part64Valid ?_
  exact compactRow24Part96Valid
