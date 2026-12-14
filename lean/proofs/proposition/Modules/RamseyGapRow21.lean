import RamseyGapCheck

private def row21Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .accepted 78 17 0 17 9,
  .accepted 9 2 9 11 0,
  .accepted 403 85 1 18 16,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 5 1 8 9 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 9 10 0,
  .accepted 24 5 0 5 1,
  .rejected 0 1 0,
  .rejected 2 4 1,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .accepted 9 2 0 10 8]

private theorem row21Part0Valid : gapChunkValid 21 0 row21Part0 = true := by
  decide +kernel

private def row21Part32 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 1 2 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 0 2 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 0 1 0]

private theorem row21Part32Valid : gapChunkValid 21 32 row21Part32 = true := by
  decide +kernel

private def row21Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 1 2 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 9 2 0 10 7,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 2 4 0,
  .rejected 0 1 0,
  .accepted 24 5 0 5 2,
  .rejected 9 10 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0]

private theorem row21Part64Valid : gapChunkValid 21 64 row21Part64 = true := by
  decide +kernel

private def row21Part96 : List GapCertificate := [
  .rejected 4 6 1,
  .accepted 5 1 8 9 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 403 85 1 18 1,
  .accepted 9 2 9 11 1,
  .accepted 78 17 0 17 8,
  .rejected 7 8 0]

private theorem row21Part96Valid : gapChunkValid 21 96 row21Part96 = true := by
  decide +kernel

def ramseyGapRow21 : List GapCertificate :=
  row21Part0 ++ row21Part32 ++ row21Part64 ++ row21Part96

theorem ramseyGapRow21Valid : gapRowValid 21 ramseyGapRow21 = true := by
  unfold ramseyGapRow21
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row21Part0Valid ?_
  refine gapChunk_append row21Part32Valid ?_
  refine gapChunk_append row21Part64Valid ?_
  exact row21Part96Valid
