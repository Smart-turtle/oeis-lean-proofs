import A401272Witness

set_option maxHeartbeats 0
set_option maxRecDepth 35000

namespace A401272

def witnessBatch00 : List SwapPlan := [⟨1, 0, 0⟩, ⟨2, 0, 0⟩, ⟨3, 20, 24⟩, ⟨4, 24, 30⟩, ⟨5, 0, 0⟩, ⟨6, 0, 0⟩, ⟨7, 0, 0⟩, ⟨8, 0, 0⟩, ⟨9, 0, 0⟩, ⟨10, 0, 0⟩]
theorem witnessBatch00_ok : witnessBatch00.all checkPlan = true := by decide +kernel

def witnessBatch01 : List SwapPlan := [⟨11, 0, 0⟩, ⟨12, 0, 0⟩, ⟨13, 66, 70⟩, ⟨14, 0, 0⟩, ⟨15, 0, 0⟩, ⟨16, 0, 0⟩, ⟨17, 80, 84⟩, ⟨18, 84, 88⟩, ⟨19, 0, 0⟩, ⟨20, 0, 0⟩]
theorem witnessBatch01_ok : witnessBatch01.all checkPlan = true := by decide +kernel

def witnessBatch02 : List SwapPlan := [⟨21, 0, 0⟩, ⟨22, 100, 102⟩, ⟨23, 102, 104⟩, ⟨24, 0, 0⟩, ⟨25, 0, 0⟩, ⟨26, 112, 114⟩, ⟨27, 112, 120⟩, ⟨28, 114, 126⟩, ⟨29, 126, 140⟩, ⟨30, 132, 140⟩]
theorem witnessBatch02_ok : witnessBatch02.all checkPlan = true := by decide +kernel

def witnessBatch03 : List SwapPlan := [⟨31, 0, 0⟩, ⟨32, 0, 0⟩, ⟨33, 0, 0⟩, ⟨34, 0, 0⟩, ⟨35, 0, 0⟩, ⟨36, 160, 162⟩, ⟨37, 160, 168⟩, ⟨38, 0, 0⟩, ⟨39, 174, 176⟩, ⟨40, 0, 0⟩]
theorem witnessBatch03_ok : witnessBatch03.all checkPlan = true := by decide +kernel

def witnessBatch04 : List SwapPlan := [⟨41, 0, 0⟩, ⟨42, 0, 0⟩, ⟨43, 0, 0⟩, ⟨44, 196, 198⟩, ⟨45, 198, 200⟩, ⟨46, 0, 0⟩, ⟨47, 0, 0⟩, ⟨48, 208, 210⟩, ⟨49, 210, 216⟩, ⟨50, 0, 0⟩]
theorem witnessBatch04_ok : witnessBatch04.all checkPlan = true := by decide +kernel

def witnessBatch05 : List SwapPlan := [⟨51, 0, 0⟩, ⟨52, 220, 224⟩, ⟨53, 222, 228⟩, ⟨54, 228, 234⟩, ⟨55, 228, 240⟩, ⟨56, 234, 246⟩, ⟨57, 246, 252⟩, ⟨58, 252, 260⟩, ⟨59, 258, 260⟩, ⟨60, 0, 0⟩]
theorem witnessBatch05_ok : witnessBatch05.all checkPlan = true := by decide +kernel

def witnessBatch06 : List SwapPlan := [⟨61, 0, 0⟩, ⟨62, 0, 0⟩, ⟨63, 272, 276⟩, ⟨64, 276, 280⟩, ⟨65, 0, 0⟩, ⟨66, 0, 0⟩, ⟨67, 0, 0⟩, ⟨68, 0, 0⟩, ⟨69, 0, 0⟩, ⟨70, 304, 306⟩]
theorem witnessBatch06_ok : witnessBatch06.all checkPlan = true := by decide +kernel

def witnessBatch07 : List SwapPlan := [⟨71, 0, 0⟩, ⟨72, 0, 0⟩, ⟨73, 0, 0⟩, ⟨74, 0, 0⟩, ⟨75, 320, 324⟩, ⟨76, 324, 330⟩, ⟨77, 330, 340⟩, ⟨78, 336, 340⟩, ⟨79, 0, 0⟩, ⟨80, 0, 0⟩]
theorem witnessBatch07_ok : witnessBatch07.all checkPlan = true := by decide +kernel

def witnessBatch08 : List SwapPlan := [⟨81, 0, 0⟩, ⟨82, 348, 352⟩, ⟨83, 0, 0⟩, ⟨84, 0, 0⟩, ⟨85, 0, 0⟩, ⟨86, 364, 366⟩, ⟨87, 366, 368⟩, ⟨88, 0, 0⟩, ⟨89, 0, 0⟩, ⟨90, 0, 0⟩]
theorem witnessBatch08_ok : witnessBatch08.all checkPlan = true := by decide +kernel

def witnessBatch09 : List SwapPlan := [⟨91, 380, 384⟩, ⟨92, 380, 390⟩, ⟨93, 0, 0⟩, ⟨94, 0, 0⟩, ⟨95, 392, 400⟩, ⟨96, 396, 402⟩, ⟨97, 402, 408⟩, ⟨98, 408, 414⟩, ⟨99, 408, 416⟩, ⟨100, 0, 0⟩]
theorem witnessBatch09_ok : witnessBatch09.all checkPlan = true := by decide +kernel

def witnessBatch10 : List SwapPlan := [⟨101, 0, 0⟩, ⟨102, 426, 440⟩, ⟨103, 432, 440⟩, ⟨104, 0, 0⟩, ⟨105, 0, 0⟩, ⟨106, 0, 0⟩, ⟨107, 0, 0⟩, ⟨108, 448, 456⟩, ⟨109, 456, 464⟩, ⟨110, 460, 462⟩]
theorem witnessBatch10_ok : witnessBatch10.all checkPlan = true := by decide +kernel

def witnessBatch11 : List SwapPlan := [⟨111, 0, 0⟩, ⟨112, 460, 468⟩, ⟨113, 468, 476⟩, ⟨114, 474, 476⟩, ⟨115, 0, 0⟩, ⟨116, 0, 0⟩, ⟨117, 0, 0⟩, ⟨118, 490, 492⟩, ⟨119, 490, 498⟩, ⟨120, 498, 500⟩]
theorem witnessBatch11_ok : witnessBatch11.all checkPlan = true := by decide +kernel

def witnessBatch12 : List SwapPlan := [⟨121, 0, 0⟩, ⟨122, 0, 0⟩, ⟨123, 0, 0⟩, ⟨124, 0, 0⟩, ⟨125, 520, 522⟩, ⟨126, 0, 0⟩, ⟨127, 528, 532⟩, ⟨128, 0, 0⟩, ⟨129, 534, 540⟩, ⟨130, 540, 544⟩]
theorem witnessBatch12_ok : witnessBatch12.all checkPlan = true := by decide +kernel

def witnessBatch13 : List SwapPlan := [⟨131, 0, 0⟩, ⟨132, 0, 0⟩, ⟨133, 550, 552⟩, ⟨134, 550, 558⟩, ⟨135, 558, 560⟩, ⟨136, 0, 0⟩, ⟨137, 0, 0⟩, ⟨138, 0, 0⟩, ⟨139, 572, 576⟩, ⟨140, 576, 580⟩]
theorem witnessBatch13_ok : witnessBatch13.all checkPlan = true := by decide +kernel

def witnessBatch14 : List SwapPlan := [⟨141, 0, 0⟩, ⟨142, 0, 0⟩, ⟨143, 0, 0⟩, ⟨144, 0, 0⟩, ⟨145, 0, 0⟩, ⟨146, 0, 0⟩, ⟨147, 608, 612⟩, ⟨148, 612, 616⟩, ⟨149, 0, 0⟩, ⟨150, 0, 0⟩]
theorem witnessBatch14_ok : witnessBatch14.all checkPlan = true := by decide +kernel

def witnessBatch15 : List SwapPlan := [⟨151, 620, 624⟩, ⟨152, 624, 630⟩, ⟨153, 0, 0⟩, ⟨154, 0, 0⟩, ⟨155, 0, 0⟩, ⟨156, 0, 0⟩, ⟨157, 644, 648⟩, ⟨158, 644, 650⟩, ⟨159, 642, 654⟩, ⟨160, 654, 660⟩]
theorem witnessBatch15_ok : witnessBatch15.all checkPlan = true := by decide +kernel

def witnessBatch16 : List SwapPlan := [⟨161, 660, 680⟩, ⟨162, 666, 672⟩, ⟨163, 672, 680⟩, ⟨164, 678, 680⟩, ⟨165, 0, 0⟩, ⟨166, 0, 0⟩, ⟨167, 0, 0⟩, ⟨168, 0, 0⟩, ⟨169, 700, 702⟩, ⟨170, 702, 704⟩]
theorem witnessBatch16_ok : witnessBatch16.all checkPlan = true := by decide +kernel

def witnessBatch17 : List SwapPlan := [⟨171, 0, 0⟩, ⟨172, 0, 0⟩, ⟨173, 0, 0⟩, ⟨174, 0, 0⟩, ⟨175, 0, 0⟩, ⟨176, 728, 732⟩, ⟨177, 732, 736⟩, ⟨178, 0, 0⟩, ⟨179, 0, 0⟩, ⟨180, 740, 744⟩]
theorem witnessBatch17_ok : witnessBatch17.all checkPlan = true := by decide +kernel

def witnessBatch18 : List SwapPlan := [⟨181, 744, 748⟩, ⟨182, 0, 0⟩, ⟨183, 0, 0⟩, ⟨184, 0, 0⟩, ⟨185, 760, 762⟩, ⟨186, 0, 0⟩, ⟨187, 0, 0⟩, ⟨188, 0, 0⟩, ⟨189, 0, 0⟩, ⟨190, 0, 0⟩]
theorem witnessBatch18_ok : witnessBatch18.all checkPlan = true := by decide +kernel

def witnessBatch19 : List SwapPlan := [⟨191, 0, 0⟩, ⟨192, 786, 792⟩, ⟨193, 792, 798⟩, ⟨194, 0, 0⟩, ⟨195, 0, 0⟩, ⟨196, 0, 0⟩, ⟨197, 0, 0⟩, ⟨198, 0, 0⟩, ⟨199, 816, 820⟩, ⟨200, 0, 0⟩]
theorem witnessBatch19_ok : witnessBatch19.all checkPlan = true := by decide +kernel

def witnessBatch20 : List SwapPlan := [⟨201, 0, 0⟩, ⟨202, 0, 0⟩, ⟨203, 832, 834⟩, ⟨204, 834, 836⟩, ⟨205, 0, 0⟩, ⟨206, 0, 0⟩, ⟨207, 0, 0⟩, ⟨208, 0, 0⟩, ⟨209, 0, 0⟩, ⟨210, 860, 864⟩]
theorem witnessBatch20_ok : witnessBatch20.all checkPlan = true := by decide +kernel

def witnessBatch21 : List SwapPlan := [⟨211, 864, 868⟩, ⟨212, 0, 0⟩, ⟨213, 0, 0⟩, ⟨214, 0, 0⟩, ⟨215, 880, 882⟩, ⟨216, 882, 888⟩, ⟨217, 888, 896⟩, ⟨218, 0, 0⟩, ⟨219, 0, 0⟩, ⟨220, 0, 0⟩]
theorem witnessBatch21_ok : witnessBatch21.all checkPlan = true := by decide +kernel

def witnessBatch22 : List SwapPlan := [⟨221, 0, 0⟩, ⟨222, 0, 0⟩, ⟨223, 0, 0⟩, ⟨224, 918, 920⟩, ⟨225, 0, 0⟩, ⟨226, 0, 0⟩, ⟨227, 928, 930⟩, ⟨228, 0, 0⟩, ⟨229, 0, 0⟩, ⟨230, 0, 0⟩]
theorem witnessBatch22_ok : witnessBatch22.all checkPlan = true := by decide +kernel

def witnessBatch23 : List SwapPlan := [⟨231, 942, 952⟩, ⟨232, 948, 952⟩, ⟨233, 0, 0⟩, ⟨234, 0, 0⟩, ⟨235, 0, 0⟩, ⟨236, 0, 0⟩, ⟨237, 968, 972⟩, ⟨238, 968, 978⟩]
theorem witnessBatch23_ok : witnessBatch23.all checkPlan = true := by decide +kernel

private theorem append_verified {xs ys : List SwapPlan}
    (hx : xs.all checkPlan = true) (hy : ys.all checkPlan = true) :
    (xs ++ ys).all checkPlan = true := by
  rw [List.all_append, hx, hy]
  rfl

def checkedPlans23 := witnessBatch23
theorem checkedPlans23_ok : checkedPlans23.all checkPlan = true := witnessBatch23_ok

def checkedPlans22 := witnessBatch22 ++ checkedPlans23
theorem checkedPlans22_ok : checkedPlans22.all checkPlan = true :=
  @append_verified witnessBatch22 checkedPlans23 witnessBatch22_ok checkedPlans23_ok

def checkedPlans21 := witnessBatch21 ++ checkedPlans22
theorem checkedPlans21_ok : checkedPlans21.all checkPlan = true :=
  @append_verified witnessBatch21 checkedPlans22 witnessBatch21_ok checkedPlans22_ok

def checkedPlans20 := witnessBatch20 ++ checkedPlans21
theorem checkedPlans20_ok : checkedPlans20.all checkPlan = true :=
  @append_verified witnessBatch20 checkedPlans21 witnessBatch20_ok checkedPlans21_ok

def checkedPlans19 := witnessBatch19 ++ checkedPlans20
theorem checkedPlans19_ok : checkedPlans19.all checkPlan = true :=
  @append_verified witnessBatch19 checkedPlans20 witnessBatch19_ok checkedPlans20_ok

def checkedPlans18 := witnessBatch18 ++ checkedPlans19
theorem checkedPlans18_ok : checkedPlans18.all checkPlan = true :=
  @append_verified witnessBatch18 checkedPlans19 witnessBatch18_ok checkedPlans19_ok

def checkedPlans17 := witnessBatch17 ++ checkedPlans18
theorem checkedPlans17_ok : checkedPlans17.all checkPlan = true :=
  @append_verified witnessBatch17 checkedPlans18 witnessBatch17_ok checkedPlans18_ok

def checkedPlans16 := witnessBatch16 ++ checkedPlans17
theorem checkedPlans16_ok : checkedPlans16.all checkPlan = true :=
  @append_verified witnessBatch16 checkedPlans17 witnessBatch16_ok checkedPlans17_ok

def checkedPlans15 := witnessBatch15 ++ checkedPlans16
theorem checkedPlans15_ok : checkedPlans15.all checkPlan = true :=
  @append_verified witnessBatch15 checkedPlans16 witnessBatch15_ok checkedPlans16_ok

def checkedPlans14 := witnessBatch14 ++ checkedPlans15
theorem checkedPlans14_ok : checkedPlans14.all checkPlan = true :=
  @append_verified witnessBatch14 checkedPlans15 witnessBatch14_ok checkedPlans15_ok

def checkedPlans13 := witnessBatch13 ++ checkedPlans14
theorem checkedPlans13_ok : checkedPlans13.all checkPlan = true :=
  @append_verified witnessBatch13 checkedPlans14 witnessBatch13_ok checkedPlans14_ok

def checkedPlans12 := witnessBatch12 ++ checkedPlans13
theorem checkedPlans12_ok : checkedPlans12.all checkPlan = true :=
  @append_verified witnessBatch12 checkedPlans13 witnessBatch12_ok checkedPlans13_ok

def checkedPlans11 := witnessBatch11 ++ checkedPlans12
theorem checkedPlans11_ok : checkedPlans11.all checkPlan = true :=
  @append_verified witnessBatch11 checkedPlans12 witnessBatch11_ok checkedPlans12_ok

def checkedPlans10 := witnessBatch10 ++ checkedPlans11
theorem checkedPlans10_ok : checkedPlans10.all checkPlan = true :=
  @append_verified witnessBatch10 checkedPlans11 witnessBatch10_ok checkedPlans11_ok

def checkedPlans09 := witnessBatch09 ++ checkedPlans10
theorem checkedPlans09_ok : checkedPlans09.all checkPlan = true :=
  @append_verified witnessBatch09 checkedPlans10 witnessBatch09_ok checkedPlans10_ok

def checkedPlans08 := witnessBatch08 ++ checkedPlans09
theorem checkedPlans08_ok : checkedPlans08.all checkPlan = true :=
  @append_verified witnessBatch08 checkedPlans09 witnessBatch08_ok checkedPlans09_ok

def checkedPlans07 := witnessBatch07 ++ checkedPlans08
theorem checkedPlans07_ok : checkedPlans07.all checkPlan = true :=
  @append_verified witnessBatch07 checkedPlans08 witnessBatch07_ok checkedPlans08_ok

def checkedPlans06 := witnessBatch06 ++ checkedPlans07
theorem checkedPlans06_ok : checkedPlans06.all checkPlan = true :=
  @append_verified witnessBatch06 checkedPlans07 witnessBatch06_ok checkedPlans07_ok

def checkedPlans05 := witnessBatch05 ++ checkedPlans06
theorem checkedPlans05_ok : checkedPlans05.all checkPlan = true :=
  @append_verified witnessBatch05 checkedPlans06 witnessBatch05_ok checkedPlans06_ok

def checkedPlans04 := witnessBatch04 ++ checkedPlans05
theorem checkedPlans04_ok : checkedPlans04.all checkPlan = true :=
  @append_verified witnessBatch04 checkedPlans05 witnessBatch04_ok checkedPlans05_ok

def checkedPlans03 := witnessBatch03 ++ checkedPlans04
theorem checkedPlans03_ok : checkedPlans03.all checkPlan = true :=
  @append_verified witnessBatch03 checkedPlans04 witnessBatch03_ok checkedPlans04_ok

def checkedPlans02 := witnessBatch02 ++ checkedPlans03
theorem checkedPlans02_ok : checkedPlans02.all checkPlan = true :=
  @append_verified witnessBatch02 checkedPlans03 witnessBatch02_ok checkedPlans03_ok

def checkedPlans01 := witnessBatch01 ++ checkedPlans02
theorem checkedPlans01_ok : checkedPlans01.all checkPlan = true :=
  @append_verified witnessBatch01 checkedPlans02 witnessBatch01_ok checkedPlans02_ok

def checkedPlans00 := witnessBatch00 ++ checkedPlans01
theorem checkedPlans00_ok : checkedPlans00.all checkPlan = true :=
  @append_verified witnessBatch00 checkedPlans01 witnessBatch00_ok checkedPlans01_ok

theorem witness_coverage : checkedPlans00.map SwapPlan.n = List.range' 1 238 := by
  decide +kernel

theorem early_even_witness (n : Nat) (hn : 1 ≤ n) (hcut : n < 239) :
    ∃ plan : SwapPlan, plan.n = n ∧ checkPlan plan = true := by
  have hm : n ∈ checkedPlans00.map SwapPlan.n := by
    rw [witness_coverage, List.mem_range'_1]
    omega
  obtain ⟨plan, hp, hn'⟩ := List.mem_map.mp hm
  exact ⟨plan, hn', List.all_eq_true.mp checkedPlans00_ok plan hp⟩

end A401272
