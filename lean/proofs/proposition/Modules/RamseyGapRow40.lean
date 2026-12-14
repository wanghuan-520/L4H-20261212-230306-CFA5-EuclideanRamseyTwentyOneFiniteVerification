import RamseyGapCheck

private def row40Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 8 9 0,
  .rejected 9 11 0,
  .rejected 6 8 1,
  .accepted 60 7 1 15 6,
  .rejected 9 11 1,
  .accepted 364 45 0 18 17,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 9 11 1,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 5 6 0,
  .rejected 4 6 0,
  .rejected 0 2 0,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 1 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 3 4 0]

private theorem row40Part0Valid : gapChunkValid 40 0 row40Part0 = true := by
  decide +kernel

private def row40Part32 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 2 5 2,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 8 10 0,
  .rejected 1 2 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 7 9 1,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 3 5 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 8 9 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .accepted 123 14 1 15 8,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 9 1,
  .rejected 0 1 0]

private theorem row40Part32Valid : gapChunkValid 40 32 row40Part32 = true := by
  decide +kernel

private def row40Part64 : List GapCertificate := [
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 5 8 1,
  .rejected 8 9 0,
  .rejected 6 8 0,
  .rejected 5 6 0,
  .rejected 8 9 0,
  .rejected 0 2 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 2 3 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 8 9 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 4 5 0]

private theorem row40Part64Valid : gapChunkValid 40 64 row40Part64 = true := by
  decide +kernel

private def row40Part96 : List GapCertificate := [
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 3 4 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 2 3 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 8 9 0,
  .rejected 5 6 0]

private theorem row40Part96Valid : gapChunkValid 40 96 row40Part96 = true := by
  decide +kernel

private def row40Part128 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 8 9 0,
  .rejected 5 8 2,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .accepted 123 14 1 15 13,
  .rejected 8 9 0,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 8 9 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 3 5 1,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 1 2 0,
  .rejected 8 10 1,
  .rejected 0 1 0,
  .rejected 4 5 0]

private theorem row40Part128Valid : gapChunkValid 40 128 row40Part128 = true := by
  decide +kernel

private def row40Part160 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 8 9 0,
  .rejected 7 8 0,
  .rejected 2 5 1,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 6 8 0,
  .rejected 3 4 0,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 1 2 0,
  .rejected 3 4 0,
  .rejected 9 10 0,
  .rejected 0 2 0,
  .rejected 4 6 1,
  .rejected 5 6 0,
  .rejected 3 4 0,
  .rejected 0 1 0,
  .rejected 0 2 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 7 9 1,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 6 7 0]

private theorem row40Part160Valid : gapChunkValid 40 160 row40Part160 = true := by
  decide +kernel

private def row40Part192 : List GapCertificate := [
  .rejected 8 10 1,
  .accepted 364 45 0 18 10,
  .rejected 9 11 0,
  .accepted 60 7 1 15 1,
  .rejected 6 8 0,
  .rejected 9 11 1,
  .rejected 8 9 0,
  .rejected 2 3 0]

private theorem row40Part192Valid : gapChunkValid 40 192 row40Part192 = true := by
  decide +kernel

def ramseyGapRow40 : List GapCertificate :=
  row40Part0 ++ row40Part32 ++ row40Part64 ++ row40Part96 ++ row40Part128 ++ row40Part160 ++ row40Part192

theorem ramseyGapRow40Valid : gapRowValid 40 ramseyGapRow40 = true := by
  unfold ramseyGapRow40
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row40Part0Valid ?_
  refine gapChunk_append row40Part32Valid ?_
  refine gapChunk_append row40Part64Valid ?_
  refine gapChunk_append row40Part96Valid ?_
  refine gapChunk_append row40Part128Valid ?_
  refine gapChunk_append row40Part160Valid ?_
  exact row40Part192Valid
