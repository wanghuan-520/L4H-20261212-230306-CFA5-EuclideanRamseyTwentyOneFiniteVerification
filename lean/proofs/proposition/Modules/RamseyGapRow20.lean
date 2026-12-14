import RamseyGapCheck

private def row20Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 2 1,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1]

private theorem row20Part0Valid : gapChunkValid 20 0 row20Part0 = true := by
  decide +kernel

private def row20Part32 : List GapCertificate := [
  .rejected 8 10 1,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 5 8 1,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 8 9 0]

private theorem row20Part32Valid : gapChunkValid 20 32 row20Part32 = true := by
  decide +kernel

private def row20Part64 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 5 8 2,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 7 8 0]

private theorem row20Part64Valid : gapChunkValid 20 64 row20Part64 = true := by
  decide +kernel

private def row20Part96 : List GapCertificate := [
  .rejected 8 10 1,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 7 8 0]

private theorem row20Part96Valid : gapChunkValid 20 96 row20Part96 = true := by
  decide +kernel

def ramseyGapRow20 : List GapCertificate :=
  row20Part0 ++ row20Part32 ++ row20Part64 ++ row20Part96

theorem ramseyGapRow20Valid : gapRowValid 20 ramseyGapRow20 = true := by
  unfold ramseyGapRow20
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row20Part0Valid ?_
  refine gapChunk_append row20Part32Valid ?_
  refine gapChunk_append row20Part64Valid ?_
  exact row20Part96Valid
