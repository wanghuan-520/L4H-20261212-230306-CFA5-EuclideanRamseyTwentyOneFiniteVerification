import RamseyGapCheck

private def row22Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .accepted 30 7 0 14 5,
  .accepted 24 5 7 9 1,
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
  .rejected 6 8 0]

private theorem row22Part0Valid : gapChunkValid 22 0 row22Part0 = true := by
  decide +kernel

private def row22Part32 : List GapCertificate := [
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
  .rejected 0 1 0]

private theorem row22Part32Valid : gapChunkValid 22 32 row22Part32 = true := by
  decide +kernel

private def row22Part64 : List GapCertificate := [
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
  .rejected 8 9 0]

private theorem row22Part64Valid : gapChunkValid 22 64 row22Part64 = true := by
  decide +kernel

private def row22Part96 : List GapCertificate := [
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
  .accepted 24 5 7 9 0,
  .accepted 30 7 0 14 2,
  .rejected 7 8 0]

private theorem row22Part96Valid : gapChunkValid 22 96 row22Part96 = true := by
  decide +kernel

def ramseyGapRow22 : List GapCertificate :=
  row22Part0 ++ row22Part32 ++ row22Part64 ++ row22Part96

theorem ramseyGapRow22Valid : gapRowValid 22 ramseyGapRow22 = true := by
  unfold ramseyGapRow22
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row22Part0Valid ?_
  refine gapChunk_append row22Part32Valid ?_
  refine gapChunk_append row22Part64Valid ?_
  exact row22Part96Valid
