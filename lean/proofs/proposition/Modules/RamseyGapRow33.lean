import RamseyGapCheck

private def row33Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .accepted 45 7 0 14 5,
  .accepted 53 7 1 15 6,
  .rejected 9 11 1,
  .accepted 39 5 8 9 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 8 10 0,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 4 7 2,
  .rejected 0 1 0,
  .rejected 5 7 0]

private theorem row33Part0Valid : gapChunkValid 33 0 row33Part0 = true := by
  decide +kernel

private def row33Part32 : List GapCertificate := [
  .rejected 0 3 2,
  .rejected 0 1 0,
  .rejected 0 3 2,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .accepted 276 35 3 10 2,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 39 5 8 9 0,
  .rejected 4 5 0,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .accepted 38 5 7 10 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 1 2 0]

private theorem row33Part32Valid : gapChunkValid 33 32 row33Part32 = true := by
  decide +kernel

private def row33Part64 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 3 8 2,
  .rejected 2 4 0,
  .rejected 4 5 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 0 4 3,
  .rejected 9 11 0,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 0 4 3,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 4 5 0]

private theorem row33Part64Valid : gapChunkValid 33 64 row33Part64 = true := by
  decide +kernel

private def row33Part96 : List GapCertificate := [
  .rejected 2 4 1,
  .rejected 3 8 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 38 5 7 10 2,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 4 5 0,
  .accepted 39 5 8 9 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .accepted 276 35 3 10 5]

private theorem row33Part96Valid : gapChunkValid 33 96 row33Part96 = true := by
  decide +kernel

private def row33Part128 : List GapCertificate := [
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 4 5 0,
  .rejected 0 3 1,
  .rejected 0 1 0,
  .rejected 0 3 1,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 4 7 1,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 1 3 1,
  .rejected 8 10 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .accepted 39 5 8 9 0]

private theorem row33Part128Valid : gapChunkValid 33 128 row33Part128 = true := by
  decide +kernel

private def row33Part160 : List GapCertificate := [
  .rejected 9 11 0,
  .accepted 53 7 1 15 1,
  .accepted 45 7 0 14 2,
  .rejected 9 10 0,
  .rejected 4 5 0]

private theorem row33Part160Valid : gapChunkValid 33 160 row33Part160 = true := by
  decide +kernel

def ramseyGapRow33 : List GapCertificate :=
  row33Part0 ++ row33Part32 ++ row33Part64 ++ row33Part96 ++ row33Part128 ++ row33Part160

theorem ramseyGapRow33Valid : gapRowValid 33 ramseyGapRow33 = true := by
  unfold ramseyGapRow33
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row33Part0Valid ?_
  refine gapChunk_append row33Part32Valid ?_
  refine gapChunk_append row33Part64Valid ?_
  refine gapChunk_append row33Part96Valid ?_
  refine gapChunk_append row33Part128Valid ?_
  exact row33Part160Valid
