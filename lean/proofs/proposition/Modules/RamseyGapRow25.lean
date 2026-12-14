import RamseyGapCheck

private def row25Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 6 7 0,
  .accepted 11 2 9 11 1,
  .accepted 41 7 1 15 6,
  .accepted 29 5 9 11 1,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 9 11 0,
  .rejected 9 11 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 5 7 1,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 4 5 0,
  .rejected 4 7 2,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 4 13 5,
  .rejected 0 14 1,
  .rejected 0 2 0]

private theorem row25Part0Valid : gapChunkValid 25 0 row25Part0 = true := by
  decide +kernel

private def row25Part32 : List GapCertificate := [
  .rejected 8 10 1,
  .rejected 7 8 0,
  .rejected 2 3 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .accepted 27 5 8 9 0,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .accepted 6 1 0 10 9,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 6 8 1,
  .rejected 4 6 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 8 0]

private theorem row25Part32Valid : gapChunkValid 25 32 row25Part32 = true := by
  decide +kernel

private def row25Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 4 6 1,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .accepted 6 1 0 10 6,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .accepted 27 5 8 9 0,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 2 3 0,
  .rejected 7 8 0,
  .rejected 8 10 0,
  .rejected 0 2 1,
  .rejected 0 14 6]

private theorem row25Part64Valid : gapChunkValid 25 64 row25Part64 = true := by
  decide +kernel

private def row25Part96 : List GapCertificate := [
  .rejected 4 13 4,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 4 7 1,
  .rejected 4 5 0,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 5 7 0,
  .rejected 8 10 1,
  .rejected 5 6 0,
  .rejected 7 8 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 8 10 1,
  .accepted 29 5 9 11 0,
  .accepted 41 7 1 15 1,
  .accepted 11 2 9 11 0,
  .rejected 6 7 0]

private theorem row25Part96Valid : gapChunkValid 25 96 row25Part96 = true := by
  decide +kernel

def ramseyGapRow25 : List GapCertificate :=
  row25Part0 ++ row25Part32 ++ row25Part64 ++ row25Part96

theorem ramseyGapRow25Valid : gapRowValid 25 ramseyGapRow25 = true := by
  unfold ramseyGapRow25
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row25Part0Valid ?_
  refine gapChunk_append row25Part32Valid ?_
  refine gapChunk_append row25Part64Valid ?_
  exact row25Part96Valid
