import RamseyGapCheck

private def row41Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .accepted 162 17 0 17 9,
  .accepted 65 7 1 15 6,
  .accepted 47 5 9 11 1,
  .accepted 121 15 1 7 4,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 4 6 1,
  .rejected 6 7 0,
  .rejected 9 11 0,
  .rejected 8 10 1,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 8 9 0,
  .rejected 5 6 0,
  .rejected 1 8 5,
  .rejected 8 10 0,
  .rejected 1 3 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 5 0]

private theorem row41Part0Valid : gapChunkValid 41 0 row41Part0 = true := by
  decide +kernel

private def row41Part32 : List GapCertificate := [
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 3 4 0,
  .rejected 9 11 1,
  .rejected 2 5 2,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 3 5 0,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .accepted 334 35 3 10 2,
  .rejected 5 7 0,
  .rejected 7 9 1,
  .rejected 8 10 0,
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 7 9 0,
  .rejected 2 3 0,
  .rejected 1 8 4,
  .rejected 0 1 0,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 3 6 2,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 8 10 1]

private theorem row41Part32Valid : gapChunkValid 41 32 row41Part32 = true := by
  decide +kernel

private def row41Part64 : List GapCertificate := [
  .rejected 7 9 0,
  .rejected 9 11 0,
  .accepted 46 5 1 11 9,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 7 9 1,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 10 1,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 4 6 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 8 9 0]

private theorem row41Part64Valid : gapChunkValid 41 64 row41Part64 = true := by
  decide +kernel

private def row41Part96 : List GapCertificate := [
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .accepted 47 5 2 12 1,
  .rejected 9 11 1,
  .rejected 7 9 1,
  .rejected 5 6 0,
  .rejected 5 6 0,
  .rejected 7 9 0,
  .rejected 9 11 0,
  .accepted 47 5 2 12 4,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 1 2 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0]

private theorem row41Part96Valid : gapChunkValid 41 96 row41Part96 = true := by
  decide +kernel

private def row41Part128 : List GapCertificate := [
  .rejected 0 2 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 6 8 1,
  .rejected 8 10 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .accepted 46 5 1 11 6,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 8 10 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 3 6 1,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 4 6 1,
  .rejected 0 1 0,
  .rejected 1 8 3,
  .rejected 2 3 0,
  .rejected 7 9 1,
  .rejected 6 8 1,
  .rejected 0 2 0,
  .rejected 8 10 1,
  .rejected 7 9 0,
  .rejected 5 7 1,
  .accepted 334 35 3 10 5,
  .rejected 8 9 0]

private theorem row41Part128Valid : gapChunkValid 41 128 row41Part128 = true := by
  decide +kernel

private def row41Part160 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 3 5 1,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 2 5 1,
  .rejected 9 11 0,
  .rejected 3 4 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 2 3 0,
  .rejected 1 3 1,
  .rejected 8 10 0,
  .rejected 1 8 2,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 7 9 1,
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 1 2 0,
  .rejected 0 2 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0]

private theorem row41Part160Valid : gapChunkValid 41 160 row41Part160 = true := by
  decide +kernel

private def row41Part192 : List GapCertificate := [
  .rejected 8 10 0,
  .rejected 9 11 1,
  .rejected 6 7 0,
  .rejected 4 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .accepted 121 15 1 7 5,
  .accepted 47 5 9 11 0,
  .accepted 65 7 1 15 1,
  .accepted 162 17 0 17 8,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 2 3 0]

private theorem row41Part192Valid : gapChunkValid 41 192 row41Part192 = true := by
  decide +kernel

def ramseyGapRow41 : List GapCertificate :=
  row41Part0 ++ row41Part32 ++ row41Part64 ++ row41Part96 ++ row41Part128 ++ row41Part160 ++ row41Part192

theorem ramseyGapRow41Valid : gapRowValid 41 ramseyGapRow41 = true := by
  unfold ramseyGapRow41
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row41Part0Valid ?_
  refine gapChunk_append row41Part32Valid ?_
  refine gapChunk_append row41Part64Valid ?_
  refine gapChunk_append row41Part96Valid ?_
  refine gapChunk_append row41Part128Valid ?_
  refine gapChunk_append row41Part160Valid ?_
  exact row41Part192Valid
