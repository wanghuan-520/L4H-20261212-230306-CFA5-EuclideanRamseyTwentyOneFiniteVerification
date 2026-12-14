import RamseyGapCheck

private def row23Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 7 8 0,
  .accepted 9 2 5 7 1,
  .accepted 97 20 1 5 3,
  .accepted 203 45 0 18 17,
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
  .rejected 5 6 0]

private theorem row23Part0Valid : gapChunkValid 23 0 row23Part0 = true := by
  decide +kernel

private def row23Part32 : List GapCertificate := [
  .rejected 0 2 1,
  .rejected 1 2 0,
  .accepted 24 5 8 9 0,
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
  .rejected 7 8 0]

private theorem row23Part32Valid : gapChunkValid 23 32 row23Part32 = true := by
  decide +kernel

private def row23Part64 : List GapCertificate := [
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
  .accepted 24 5 8 9 0,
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
  .rejected 9 10 0]

private theorem row23Part64Valid : gapChunkValid 23 64 row23Part64 = true := by
  decide +kernel

private def row23Part96 : List GapCertificate := [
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
  .accepted 203 45 0 18 10,
  .accepted 97 20 1 5 3,
  .accepted 9 2 5 7 0,
  .rejected 7 8 0]

private theorem row23Part96Valid : gapChunkValid 23 96 row23Part96 = true := by
  decide +kernel

def ramseyGapRow23 : List GapCertificate :=
  row23Part0 ++ row23Part32 ++ row23Part64 ++ row23Part96

theorem ramseyGapRow23Valid : gapRowValid 23 ramseyGapRow23 = true := by
  unfold ramseyGapRow23
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row23Part0Valid ?_
  refine gapChunk_append row23Part32Valid ?_
  refine gapChunk_append row23Part64Valid ?_
  exact row23Part96Valid
