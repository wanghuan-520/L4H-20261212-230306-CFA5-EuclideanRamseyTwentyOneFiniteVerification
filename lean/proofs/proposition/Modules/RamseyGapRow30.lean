import RamseyGapCheck

private def row30Part0 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 6 8 1,
  .accepted 32 5 7 9 1,
  .accepted 6 1 0 3 2,
  .rejected 8 10 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 6 7 0,
  .rejected 0 2 0,
  .rejected 4 5 0,
  .rejected 8 9 0,
  .rejected 4 6 0,
  .rejected 1 3 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 1,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 8 0,
  .rejected 7 9 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 6 8 1]

private theorem row30Part0Valid : gapChunkValid 30 0 row30Part0 = true := by
  decide +kernel

private def row30Part32 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 9 10 0,
  .rejected 5 7 0,
  .rejected 7 9 1,
  .rejected 4 6 0,
  .rejected 4 6 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 0 1 0,
  .rejected 3 6 2,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 9 0,
  .rejected 8 10 1,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 9 10 0,
  .rejected 8 10 1,
  .rejected 6 8 0,
  .rejected 4 5 0,
  .rejected 0 2 1,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 4 5 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 11 3,
  .rejected 9 10 0]

private theorem row30Part32Valid : gapChunkValid 30 32 row30Part32 = true := by
  decide +kernel

private def row30Part64 : List GapCertificate := [
  .rejected 0 1 0,
  .rejected 5 7 1,
  .rejected 4 6 0,
  .rejected 0 1 0,
  .rejected 1 2 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 6 7 0,
  .rejected 7 9 1,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 9 11 1,
  .rejected 7 9 0,
  .rejected 6 7 0,
  .rejected 0 1 0,
  .rejected 5 6 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 4 6 1,
  .rejected 5 7 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 7 11 3,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 4 5 0,
  .rejected 6 7 0,
  .rejected 7 8 0,
  .rejected 0 2 0,
  .rejected 4 5 0]

private theorem row30Part64Valid : gapChunkValid 30 64 row30Part64 = true := by
  decide +kernel

private def row30Part96 : List GapCertificate := [
  .rejected 6 8 1,
  .rejected 8 10 0,
  .rejected 9 10 0,
  .rejected 5 6 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 8 10 0,
  .rejected 8 9 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 3 6 1,
  .rejected 0 1 0,
  .rejected 7 9 1,
  .rejected 0 1 0,
  .rejected 0 1 0,
  .rejected 9 10 0,
  .rejected 4 6 0,
  .rejected 4 6 1,
  .rejected 7 9 0,
  .rejected 5 7 1,
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0,
  .rejected 7 9 0,
  .rejected 7 9 0,
  .rejected 7 8 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 6 8 0,
  .rejected 0 1 0]

private theorem row30Part96Valid : gapChunkValid 30 96 row30Part96 = true := by
  decide +kernel

private def row30Part128 : List GapCertificate := [
  .rejected 9 10 0,
  .rejected 1 2 0,
  .rejected 0 1 0,
  .rejected 1 3 1,
  .rejected 4 6 1,
  .rejected 8 9 0,
  .rejected 4 5 0,
  .rejected 0 2 0,
  .rejected 6 7 0,
  .rejected 9 10 0,
  .rejected 9 11 0,
  .rejected 9 10 0,
  .rejected 0 1 0,
  .rejected 7 8 0,
  .rejected 6 7 0,
  .rejected 6 7 0,
  .rejected 8 10 1,
  .accepted 6 1 0 3 1,
  .accepted 32 5 7 9 0,
  .rejected 6 8 0,
  .rejected 9 10 0,
  .rejected 5 6 0]

private theorem row30Part128Valid : gapChunkValid 30 128 row30Part128 = true := by
  decide +kernel

def ramseyGapRow30 : List GapCertificate :=
  row30Part0 ++ row30Part32 ++ row30Part64 ++ row30Part96 ++ row30Part128

theorem ramseyGapRow30Valid : gapRowValid 30 ramseyGapRow30 = true := by
  unfold ramseyGapRow30
  try simp only [List.append_assoc]
  apply gapRow_of_chunk rfl
  refine gapChunk_append row30Part0Valid ?_
  refine gapChunk_append row30Part32Valid ?_
  refine gapChunk_append row30Part64Valid ?_
  refine gapChunk_append row30Part96Valid ?_
  exact row30Part128Valid
