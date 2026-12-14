import RamseyGapCheck

private def row13Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .accepted 3 1 9 11 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .accepted 3 1 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 3 10 2,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 3 6 2,
  .rejected 9 11 1,
  .accepted 14 5 7 8 0,
  .rejected 7 8 0,
  .rejected 8 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 2 3 0]

private theorem row13Part0Valid : gapChunkValid 13 0 row13Part0 = true := by
  decide +kernel

private def row13Part32 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 3 4 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 8 10 0,
  .rejected 7 8 0,
  .accepted 14 5 7 8 0,
  .rejected 9 11 0,
  .rejected 3 6 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 3 10 5,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 4 6 0,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .accepted 3 1 0 1 0,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 9 11 0]

private theorem row13Part32Valid : gapChunkValid 13 32 row13Part32 = true := by
  decide +kernel

private def row13Part64 : List GapCertificate := [
  .accepted 3 1 9 11 1]

private theorem row13Part64Valid : gapChunkValid 13 64 row13Part64 = true := by
  decide +kernel

def ramseyGapRow13 : List GapCertificate :=
  row13Part0 ++ row13Part32 ++ row13Part64

theorem ramseyGapRow13Valid : gapRowValid 13 ramseyGapRow13 = true := by
  unfold ramseyGapRow13
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row13Part0Valid ?_
  refine gapChunk_append row13Part32Valid ?_
  exact row13Part64Valid
