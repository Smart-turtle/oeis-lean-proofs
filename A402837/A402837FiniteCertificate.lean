import A402837Numeric00
import A402837Numeric01
import A402837Numeric02
import A402837Numeric03
import A402837Numeric04
import A402837Numeric05
import A402837Numeric06
import A402837Numeric07
import A402837Numeric08
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option exponentiation.threshold 1000
namespace A402837Finite

theorem append_checked {a b : List (List Nat)}
    (ha : a.all certifyShape = true) (hb : b.all certifyShape = true) :
    (a ++ b).all certifyShape = true := by
  rw [List.all_append, ha, hb]
  rfl

def joined62 := shapeBatch62
theorem joined62_ok : joined62.all certifyShape = true := shapeBatch62_ok

def joined61 := shapeBatch61 ++ joined62
theorem joined61_ok : joined61.all certifyShape = true :=
  @append_checked shapeBatch61 joined62 shapeBatch61_ok joined62_ok

def joined60 := shapeBatch60 ++ joined61
theorem joined60_ok : joined60.all certifyShape = true :=
  @append_checked shapeBatch60 joined61 shapeBatch60_ok joined61_ok

def joined59 := shapeBatch59 ++ joined60
theorem joined59_ok : joined59.all certifyShape = true :=
  @append_checked shapeBatch59 joined60 shapeBatch59_ok joined60_ok

def joined58 := shapeBatch58 ++ joined59
theorem joined58_ok : joined58.all certifyShape = true :=
  @append_checked shapeBatch58 joined59 shapeBatch58_ok joined59_ok

def joined57 := shapeBatch57 ++ joined58
theorem joined57_ok : joined57.all certifyShape = true :=
  @append_checked shapeBatch57 joined58 shapeBatch57_ok joined58_ok

def joined56 := shapeBatch56 ++ joined57
theorem joined56_ok : joined56.all certifyShape = true :=
  @append_checked shapeBatch56 joined57 shapeBatch56_ok joined57_ok

def joined55 := shapeBatch55 ++ joined56
theorem joined55_ok : joined55.all certifyShape = true :=
  @append_checked shapeBatch55 joined56 shapeBatch55_ok joined56_ok

def joined54 := shapeBatch54 ++ joined55
theorem joined54_ok : joined54.all certifyShape = true :=
  @append_checked shapeBatch54 joined55 shapeBatch54_ok joined55_ok

def joined53 := shapeBatch53 ++ joined54
theorem joined53_ok : joined53.all certifyShape = true :=
  @append_checked shapeBatch53 joined54 shapeBatch53_ok joined54_ok

def joined52 := shapeBatch52 ++ joined53
theorem joined52_ok : joined52.all certifyShape = true :=
  @append_checked shapeBatch52 joined53 shapeBatch52_ok joined53_ok

def joined51 := shapeBatch51 ++ joined52
theorem joined51_ok : joined51.all certifyShape = true :=
  @append_checked shapeBatch51 joined52 shapeBatch51_ok joined52_ok

def joined50 := shapeBatch50 ++ joined51
theorem joined50_ok : joined50.all certifyShape = true :=
  @append_checked shapeBatch50 joined51 shapeBatch50_ok joined51_ok

def joined49 := shapeBatch49 ++ joined50
theorem joined49_ok : joined49.all certifyShape = true :=
  @append_checked shapeBatch49 joined50 shapeBatch49_ok joined50_ok

def joined48 := shapeBatch48 ++ joined49
theorem joined48_ok : joined48.all certifyShape = true :=
  @append_checked shapeBatch48 joined49 shapeBatch48_ok joined49_ok

def joined47 := shapeBatch47 ++ joined48
theorem joined47_ok : joined47.all certifyShape = true :=
  @append_checked shapeBatch47 joined48 shapeBatch47_ok joined48_ok

def joined46 := shapeBatch46 ++ joined47
theorem joined46_ok : joined46.all certifyShape = true :=
  @append_checked shapeBatch46 joined47 shapeBatch46_ok joined47_ok

def joined45 := shapeBatch45 ++ joined46
theorem joined45_ok : joined45.all certifyShape = true :=
  @append_checked shapeBatch45 joined46 shapeBatch45_ok joined46_ok

def joined44 := shapeBatch44 ++ joined45
theorem joined44_ok : joined44.all certifyShape = true :=
  @append_checked shapeBatch44 joined45 shapeBatch44_ok joined45_ok

def joined43 := shapeBatch43 ++ joined44
theorem joined43_ok : joined43.all certifyShape = true :=
  @append_checked shapeBatch43 joined44 shapeBatch43_ok joined44_ok

def joined42 := shapeBatch42 ++ joined43
theorem joined42_ok : joined42.all certifyShape = true :=
  @append_checked shapeBatch42 joined43 shapeBatch42_ok joined43_ok

def joined41 := shapeBatch41 ++ joined42
theorem joined41_ok : joined41.all certifyShape = true :=
  @append_checked shapeBatch41 joined42 shapeBatch41_ok joined42_ok

def joined40 := shapeBatch40 ++ joined41
theorem joined40_ok : joined40.all certifyShape = true :=
  @append_checked shapeBatch40 joined41 shapeBatch40_ok joined41_ok

def joined39 := shapeBatch39 ++ joined40
theorem joined39_ok : joined39.all certifyShape = true :=
  @append_checked shapeBatch39 joined40 shapeBatch39_ok joined40_ok

def joined38 := shapeBatch38 ++ joined39
theorem joined38_ok : joined38.all certifyShape = true :=
  @append_checked shapeBatch38 joined39 shapeBatch38_ok joined39_ok

def joined37 := shapeBatch37 ++ joined38
theorem joined37_ok : joined37.all certifyShape = true :=
  @append_checked shapeBatch37 joined38 shapeBatch37_ok joined38_ok

def joined36 := shapeBatch36 ++ joined37
theorem joined36_ok : joined36.all certifyShape = true :=
  @append_checked shapeBatch36 joined37 shapeBatch36_ok joined37_ok

def joined35 := shapeBatch35 ++ joined36
theorem joined35_ok : joined35.all certifyShape = true :=
  @append_checked shapeBatch35 joined36 shapeBatch35_ok joined36_ok

def joined34 := shapeBatch34 ++ joined35
theorem joined34_ok : joined34.all certifyShape = true :=
  @append_checked shapeBatch34 joined35 shapeBatch34_ok joined35_ok

def joined33 := shapeBatch33 ++ joined34
theorem joined33_ok : joined33.all certifyShape = true :=
  @append_checked shapeBatch33 joined34 shapeBatch33_ok joined34_ok

def joined32 := shapeBatch32 ++ joined33
theorem joined32_ok : joined32.all certifyShape = true :=
  @append_checked shapeBatch32 joined33 shapeBatch32_ok joined33_ok

def joined31 := shapeBatch31 ++ joined32
theorem joined31_ok : joined31.all certifyShape = true :=
  @append_checked shapeBatch31 joined32 shapeBatch31_ok joined32_ok

def joined30 := shapeBatch30 ++ joined31
theorem joined30_ok : joined30.all certifyShape = true :=
  @append_checked shapeBatch30 joined31 shapeBatch30_ok joined31_ok

def joined29 := shapeBatch29 ++ joined30
theorem joined29_ok : joined29.all certifyShape = true :=
  @append_checked shapeBatch29 joined30 shapeBatch29_ok joined30_ok

def joined28 := shapeBatch28 ++ joined29
theorem joined28_ok : joined28.all certifyShape = true :=
  @append_checked shapeBatch28 joined29 shapeBatch28_ok joined29_ok

def joined27 := shapeBatch27 ++ joined28
theorem joined27_ok : joined27.all certifyShape = true :=
  @append_checked shapeBatch27 joined28 shapeBatch27_ok joined28_ok

def joined26 := shapeBatch26 ++ joined27
theorem joined26_ok : joined26.all certifyShape = true :=
  @append_checked shapeBatch26 joined27 shapeBatch26_ok joined27_ok

def joined25 := shapeBatch25 ++ joined26
theorem joined25_ok : joined25.all certifyShape = true :=
  @append_checked shapeBatch25 joined26 shapeBatch25_ok joined26_ok

def joined24 := shapeBatch24 ++ joined25
theorem joined24_ok : joined24.all certifyShape = true :=
  @append_checked shapeBatch24 joined25 shapeBatch24_ok joined25_ok

def joined23 := shapeBatch23 ++ joined24
theorem joined23_ok : joined23.all certifyShape = true :=
  @append_checked shapeBatch23 joined24 shapeBatch23_ok joined24_ok

def joined22 := shapeBatch22 ++ joined23
theorem joined22_ok : joined22.all certifyShape = true :=
  @append_checked shapeBatch22 joined23 shapeBatch22_ok joined23_ok

def joined21 := shapeBatch21 ++ joined22
theorem joined21_ok : joined21.all certifyShape = true :=
  @append_checked shapeBatch21 joined22 shapeBatch21_ok joined22_ok

def joined20 := shapeBatch20 ++ joined21
theorem joined20_ok : joined20.all certifyShape = true :=
  @append_checked shapeBatch20 joined21 shapeBatch20_ok joined21_ok

def joined19 := shapeBatch19 ++ joined20
theorem joined19_ok : joined19.all certifyShape = true :=
  @append_checked shapeBatch19 joined20 shapeBatch19_ok joined20_ok

def joined18 := shapeBatch18 ++ joined19
theorem joined18_ok : joined18.all certifyShape = true :=
  @append_checked shapeBatch18 joined19 shapeBatch18_ok joined19_ok

def joined17 := shapeBatch17 ++ joined18
theorem joined17_ok : joined17.all certifyShape = true :=
  @append_checked shapeBatch17 joined18 shapeBatch17_ok joined18_ok

def joined16 := shapeBatch16 ++ joined17
theorem joined16_ok : joined16.all certifyShape = true :=
  @append_checked shapeBatch16 joined17 shapeBatch16_ok joined17_ok

def joined15 := shapeBatch15 ++ joined16
theorem joined15_ok : joined15.all certifyShape = true :=
  @append_checked shapeBatch15 joined16 shapeBatch15_ok joined16_ok

def joined14 := shapeBatch14 ++ joined15
theorem joined14_ok : joined14.all certifyShape = true :=
  @append_checked shapeBatch14 joined15 shapeBatch14_ok joined15_ok

def joined13 := shapeBatch13 ++ joined14
theorem joined13_ok : joined13.all certifyShape = true :=
  @append_checked shapeBatch13 joined14 shapeBatch13_ok joined14_ok

def joined12 := shapeBatch12 ++ joined13
theorem joined12_ok : joined12.all certifyShape = true :=
  @append_checked shapeBatch12 joined13 shapeBatch12_ok joined13_ok

def joined11 := shapeBatch11 ++ joined12
theorem joined11_ok : joined11.all certifyShape = true :=
  @append_checked shapeBatch11 joined12 shapeBatch11_ok joined12_ok

def joined10 := shapeBatch10 ++ joined11
theorem joined10_ok : joined10.all certifyShape = true :=
  @append_checked shapeBatch10 joined11 shapeBatch10_ok joined11_ok

def joined09 := shapeBatch09 ++ joined10
theorem joined09_ok : joined09.all certifyShape = true :=
  @append_checked shapeBatch09 joined10 shapeBatch09_ok joined10_ok

def joined08 := shapeBatch08 ++ joined09
theorem joined08_ok : joined08.all certifyShape = true :=
  @append_checked shapeBatch08 joined09 shapeBatch08_ok joined09_ok

def joined07 := shapeBatch07 ++ joined08
theorem joined07_ok : joined07.all certifyShape = true :=
  @append_checked shapeBatch07 joined08 shapeBatch07_ok joined08_ok

def joined06 := shapeBatch06 ++ joined07
theorem joined06_ok : joined06.all certifyShape = true :=
  @append_checked shapeBatch06 joined07 shapeBatch06_ok joined07_ok

def joined05 := shapeBatch05 ++ joined06
theorem joined05_ok : joined05.all certifyShape = true :=
  @append_checked shapeBatch05 joined06 shapeBatch05_ok joined06_ok

def joined04 := shapeBatch04 ++ joined05
theorem joined04_ok : joined04.all certifyShape = true :=
  @append_checked shapeBatch04 joined05 shapeBatch04_ok joined05_ok

def joined03 := shapeBatch03 ++ joined04
theorem joined03_ok : joined03.all certifyShape = true :=
  @append_checked shapeBatch03 joined04 shapeBatch03_ok joined04_ok

def joined02 := shapeBatch02 ++ joined03
theorem joined02_ok : joined02.all certifyShape = true :=
  @append_checked shapeBatch02 joined03 shapeBatch02_ok joined03_ok

def joined01 := shapeBatch01 ++ joined02
theorem joined01_ok : joined01.all certifyShape = true :=
  @append_checked shapeBatch01 joined02 shapeBatch01_ok joined02_ok

def joined00 := shapeBatch00 ++ joined01
theorem joined00_ok : joined00.all certifyShape = true :=
  @append_checked shapeBatch00 joined01 shapeBatch00_ok joined01_ok

def allBatches : List (List Nat) := joined00

theorem batches_cover : allBatches = shapes := by decide +kernel

theorem list_certificate : allBatches.all certifyShape = true :=
  joined00_ok

theorem shape_certificate : shapes.all certifyShape = true :=
  batches_cover ▸ list_certificate

theorem certify_of_fits {es : List Nat} (he : ∀ e ∈ es, 0 < e)
    (hnonempty : es ≠ []) (hsorted : es.Pairwise (· ≥ ·))
    (hbudget : compressed es ≤ limit) : certifyShape es = true :=
  (List.all_eq_true.mp shape_certificate) es (mem_shapes_of_fits he hnonempty hsorted hbudget)

theorem values :
    known 1 = 1 ∧ known 2160 = 212 ∧ known 4320 = 382 ∧ known 2880 = 289 ∧
    known 59875200 = 525030 ∧ defective [7, 5, 2, 1, 1] = limit := by decide +kernel

#print axioms shape_certificate
#print axioms certify_of_fits
#print axioms values

end A402837Finite
