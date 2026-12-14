import RamseyGapCheck

private def row17Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 9 10 0,
  .accepted 4 1 6 8 1,
  .accepted 161 45 0 18 17,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 1 3 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 1 8 5,
  .rejected 2 4 1,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 7 2,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .accepted 4 1 0 1 0,
  .rejected 4 6 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 2 16 6,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 8 10 1,
  .rejected 5 6 0]

private theorem row17Part0Valid : gapChunkValid 17 0 row17Part0 = true := by
  decide +kernel

private def row17Part32 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 8 2,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 7 9 1,
  .accepted 4 1 2 7 4,
  .rejected 9 10 0,
  .rejected 9 10 0,
  .accepted 4 1 2 7 1,
  .rejected 7 9 0,
  .rejected 0 2 1,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 3 8 3,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 0 2 1,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 2 16 1,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 7 9 1]

private theorem row17Part32Valid : gapChunkValid 17 32 row17Part32 = true := by
  decide +kernel

private def row17Part64 : List GapCertificate := [
  .rejected 4 6 1,
  .accepted 4 1 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 5 7 0,
  .rejected 4 7 1,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 2 4 0,
  .rejected 1 8 2,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 1 3 1,
  .rejected 9 11 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .accepted 161 45 0 18 10,
  .accepted 4 1 6 8 0,
  .rejected 9 10 0]

private theorem row17Part64Valid : gapChunkValid 17 64 row17Part64 = true := by
  decide +kernel

def ramseyGapRow17 : List GapCertificate :=
  row17Part0 ++ row17Part32 ++ row17Part64

theorem ramseyGapRow17Valid : gapRowValid 17 ramseyGapRow17 = true := by
  unfold ramseyGapRow17
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row17Part0Valid ?_
  refine gapChunk_append row17Part32Valid ?_
  exact row17Part64Valid
