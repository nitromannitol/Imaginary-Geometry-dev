/-
Root file, not part of the library: it derives node 35.3 from the pieces below; the open ones carry `sorry`.

Open: `menu35` (refereed TRUE; derived in MenuRoot.lean).
The other 13 pieces (refereed TRUE) are proved, modules `N35_3...`.
A piece named here as proved may still carry `sorry` below; use the theorem of the module.
Compiled with the modules of `main` (commit e8d2a1a5).
-/
import IGBlueprint.S35TargetsData
import IGBlueprint.S35Fusion
import IGBlueprint.Lib.N5_4GraphLaw
import IGBlueprint.S35Targets

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

theorem sums35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (e : ℝ) (he : e ≠ 0) : (w.retarget K e).legal := by
  sorry

theorem poleField35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (e : ℝ) (he : e ≠ 0) (hl : (w.retarget K e).legal) :
    HasLawOn (w.field K) (targetField K e) ((w.retarget K e).field K) := by
  sorry

theorem polePush35 (K : ℝ) (w : Word) (hK : 0 < K) (e : ℝ) (he : e ≠ 0)
    (hl : (w.retarget K e).legal)
    (hp : HasLawOn (w.field K) (targetField K e) ((w.retarget K e).field K)) :
    HasLawOn (w.field K) (fun h => ((boundaryTarget K w e h).map (targetMap (-e)),
      targetField K e h)) (paired K (w.retarget K e)) := by
  sorry

theorem polePair35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (e : ℝ) (he : e ≠ 0) :
    (w.retarget K e).legal ∧
    HasLawOn (w.field K) (fun h => ((boundaryTarget K w e h).map (targetMap (-e)),
      targetField K e h)) (paired K (w.retarget K e)) := by
  have hl := sums35 K w hK hw e he
  exact ⟨hl, polePush35 K w (by linarith) e he hl (poleField35 K w hK hw e he hl)⟩

theorem circular35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (u : ℂ) (hu : u ∈ H) :
    let a := w.circular K u
    a.legal ∧ a.total = K-6 ∧ a.strength K = 0 := by
  sorry

theorem baseRead35 (K : ℝ) (hK : 0 < K) :
    ∃ G : CircleWord × DiskField → Radial, Measurable G ∧
      ∀ a : CircleWord, a.legal → DiskVersion K 0 0 a (fun h => G (a,h)) := by
  sorry

theorem lower35 (K : ℝ) (hK : 0 < K) (C : ℝ) (a : CircleWord) (ha : a.legal) :
    (diskK K 0 C a).map (fun x : DiskPair => (x.1, shift x.2 (-C))) =
      diskK K 0 0 a := by
  sorry

theorem buildRead35 (K : ℝ) (G : CircleWord × DiskField → Radial) (hm : Measurable G)
    (hb : ∀ a : CircleWord, a.legal → DiskVersion K 0 0 a (fun h => G (a,h)))
    (hl : ∀ C (a : CircleWord), a.legal →
      (diskK K 0 C a).map (fun x : DiskPair => (x.1, shift x.2 (-C))) =
        diskK K 0 0 a) :
    ∃ F : (ℝ × CircleWord) × DiskField → Radial, Measurable F ∧
      ∀ C (a : CircleWord), a.legal → DiskVersion K 0 C a (fun h => F ((C,a),h)) := by
  sorry

theorem reader35 (K : ℝ) (hK : 0 < K) :
    Measurable (jointDisk K 0) ∧ ∀ (C : ℝ) (a : CircleWord), a.legal →
      DiskVersion K 0 C a (fun h => jointDisk K 0 ((C,a),h)) := by
  obtain ⟨G,hm,hb⟩ := baseRead35 K hK
  unfold jointDisk
  exact Classical.epsilon_spec (buildRead35 K G hm hb (lower35 K hK))

theorem diskField35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (u : ℂ) (hu : u ∈ H)
    (ha : let a := w.circular K u
          a.legal ∧ a.total = K-6 ∧ a.strength K = 0) :
    HasLawOn (w.field K) (diskTargetField K u)
      (gffLaw dWin ((w.circular K u).harmonic K (w.diskConstant K u))) := by
  sorry

theorem diskPush35 (K : ℝ) (hK : 0 < K) (a : CircleWord) (ha : a.legal)
    (C : ℝ) (F : DiskField → Radial) (hv : DiskVersion K 0 C a F)
    (P : Measure HField) (g : HField → DiskField)
    (hg : HasLawOn P g (gffLaw dWin (a.harmonic K C))) :
    HasLawOn P (fun h => (F (g h),g h)) (diskK K 0 C a) := by
  sorry

theorem diskPair35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (u : ℂ) (hu : u ∈ H)
    (ha : let a := w.circular K u
          a.legal ∧ a.total = K-6 ∧ a.strength K = 0)
    (hv : DiskVersion K 0 (w.diskConstant K u) (w.circular K u)
      (fun h => jointDisk K 0 ((w.diskConstant K u,w.circular K u),h))) :
    let a := w.circular K u
    let C := w.diskConstant K u
    DiskVersion K 0 C a (diskVersion K 0 C a) ∧
    HasLawOn (w.field K) (fun h => (radialTarget K w u h,diskTargetField K u h))
      (diskK K 0 C a) := by
  refine ⟨?_, diskPush35 K (by linarith) _ ha.1 _ _ hv _ _ (diskField35 K w hK hw u hu ha)⟩
  unfold diskVersion
  exact Classical.epsilon_spec (show ∃ F,
    DiskVersion K 0 (w.diskConstant K u) (w.circular K u) F from ⟨_,hv⟩)

def Inside35 (K : ℝ) (w : Word) (f : SphereMap) (u : ℂ) :=
  interiorGraph K w u ∧
    (∀ᵐ h ∂w.field K, let r := radialTarget K w u h
      Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) ∧
      (K < 8 → r.fuses (w.circular K u)))

theorem transfer35 (K : ℝ) (hK : 0 < K) (a : CircleWord) (ha : a.legal)
    (C : ℝ) (P : Measure HField) (X : HField → Radial) (g : HField → DiskField)
    (hd : HasLawOn P (fun h => (X h,g h)) (diskK K 0 C a))
    (ht : ∀ᵐ r ∂radial K (0/Real.sqrt K) a,
      r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0))
    (hf : K < 8 → lastFusion K 0 C a) :
    ∀ᵐ h ∂P, (X h).life = ⊤ ∧ (X h).valid ∧
      Tendsto (X h).tip atTop (𝓝 0) ∧ (K < 8 → (X h).fuses a) := by
  sorry

theorem physicalLimit35 (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (u : ℂ) (hu : u ∈ H) (r : Radial) (ht : Tendsto r.tip atTop (𝓝 0)) :
    Tendsto (fun t => f (diskToHalf u (pt (r.tip t)))) atTop (𝓝 (f (pt u))) := by
  sorry

theorem interior35 (K : ℝ) (w : Word) (hK : 4 < K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (u : ℂ) (hu : u ∈ H)
    (ha : let a := w.circular K u
          a.legal ∧ a.total = K-6 ∧ a.strength K = 0)
    (hd : let a := w.circular K u
          let C := w.diskConstant K u
          DiskVersion K 0 C a (diskVersion K 0 C a) ∧
          HasLawOn (w.field K) (fun h => (radialTarget K w u h,diskTargetField K u h))
            (diskK K 0 C a))
    (ht : let a := w.circular K u
          (∀ᵐ r ∂radial K (0/Real.sqrt K) a,
            r.life = ⊤ ∧ r.valid ∧ Tendsto r.tip atTop (𝓝 0)) ∧
          (a.total < K/2-2 → lastFusion K 0 (w.diskConstant K u) a)) :
    Inside35 K w f u := by
  have hr := transfer35 K (by linarith) (w.circular K u) ha.1 (w.diskConstant K u)
    (w.field K) (radialTarget K w u) (diskTargetField K u) hd.2 ht.1
    (fun h => ht.2 (by rw [ha.2.1]; linarith))
  refine ⟨⟨ha.1, ha.2.1, ha.2.2, hd.1, hd.2, ?_⟩, ?_⟩
  · filter_upwards [hr] with h hh
    exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
  · filter_upwards [hr] with h hh
    exact ⟨physicalLimit35 U x y f hf u hu _ hh.2.2.1, hh.2.2.2⟩

def Advance35 (U : Region) (v u : Sph) (a b : Curve) :=
  a.start = b.start ∧
  ∀ t ∈ unitInterval, ∀ s ∈ unitInterval, a.part 0 t = b.part 0 s →
    availableTogether U v u a t →
    ∃ t' ∈ Ioc t 1, ∃ s' ∈ Ioc s 1, a.part 0 t' = b.part 0 s'

structure Menu35 where
  accept : ℕ → Curve → Prop
  short : ℕ → Curve → Curve → Prop
  readExit : ℕ → Curve → HField → Curve

def Predict35 (M : Menu35) (h : HField) (a : Curve) :=
  ∀ i t, t ∈ unitInterval → M.accept i (a.part 0 t) →
    ∃ r ∈ Icc t 1, a.part 0 r = M.readExit i (a.part 0 t) h ∧
      ¬ M.short i (a.part 0 t) (a.part 0 r)

def Covers35 (M : Menu35) (U : Region) (v u : Sph) (a b : Curve) :=
  ∀ t ∈ unitInterval, ∀ s ∈ unitInterval, a.part 0 t = b.part 0 s →
    availableTogether U v u a t →
    ∃ i l r, l ∈ unitInterval ∧ r ∈ unitInterval ∧
      a.part 0 l = b.part 0 r ∧ M.accept i (a.part 0 l) ∧
      (∀ t' ∈ Icc l t, M.short i (a.part 0 l) (a.part 0 t')) ∧
      (∀ s' ∈ Icc r s, M.short i (b.part 0 r) (b.part 0 s'))

theorem advanceFrom35 (M : Menu35) (U : Region) (v u : Sph) (a b : Curve)
    (h : HField) (hs : a.start = b.start) (ha : Predict35 M h a)
    (hb : Predict35 M h b) (hc : Covers35 M U v u a b) :
    Advance35 U v u a b := by
  refine ⟨hs, ?_⟩
  intro t ht s hs' he hav
  obtain ⟨i,l,r,hl,hr,ep,ok,hf,hg⟩ := hc t ht s hs' he hav
  obtain ⟨t',ht',ea,na⟩ := ha i l hl ok
  obtain ⟨s',hs'',eb,nb⟩ := hb i r hr (ep ▸ ok)
  have h1 : t < t' := lt_of_not_ge fun hle => na (hf t' ⟨ht'.1,hle⟩)
  have h2 : s < s' := lt_of_not_ge fun hle => nb (hg s' ⟨hs''.1,hle⟩)
  exact ⟨t',⟨h1,ht'.2⟩,s',⟨h2,hs''.2⟩,by rw [ea,eb,ep]⟩

theorem menu35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (hg : FieldGraph K w (graphPath K w))
    (hi : ∀ u ∈ H, Inside35 K w f u)
    (hb : ∀ e, e ≠ 0 → boundaryGraph K w e)
    (v u : Sph) (hv : v ∈ closure half) (hu : u ∈ closure half) (hne : u ≠ v) :
    ∃ M : Menu35, ∀ᵐ h ∂w.field K,
      let a := (targetBranch K w v h).map f
      let b := (targetBranch K w u h).map f
      a.start = b.start ∧ Predict35 M h a ∧ Predict35 M h b ∧
        Covers35 M U (f v) (f u) a b := by
  sorry

theorem advance35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (hg : FieldGraph K w (graphPath K w))
    (hi : ∀ u ∈ H, Inside35 K w f u)
    (hb : ∀ e, e ≠ 0 → boundaryGraph K w e)
    (v u : Sph) (hv : v ∈ closure half) (hu : u ∈ closure half) (hne : u ≠ v) :
    ∀ᵐ h ∂w.field K, Advance35 U (f v) (f u)
      ((targetBranch K w v h).map f) ((targetBranch K w u h).map f) := by
  obtain ⟨M,hM⟩ := menu35 K w hK hw U x y f hf hg hi hb v u hv hu hne
  filter_upwards [hM] with h hh
  exact advanceFrom35 M U (f v) (f u) _ _ h hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

theorem max35 (U : Region) (v u : Sph) (a b : Curve) (h : Advance35 U v u a b) :
    ∃ t ∈ unitInterval, ∃ s ∈ unitInterval,
      a.part 0 t = b.part 0 s ∧ ¬ availableTogether U v u a t := by
  sorry

theorem splitAt35 (U : Region) (v u : Sph) (a b : Curve)
    (t s : ℝ) (ht : t ∈ unitInterval) (hs : s ∈ unitInterval)
    (he : a.part 0 t = b.part 0 s) (hn : ¬ availableTogether U v u a t) :
    agreeToSplit U v u a b := by
  sorry

theorem close35 (U : Region) (v u : Sph) (a b : Curve) (h : Advance35 U v u a b) :
    agreeToSplit U v u a b := by
  obtain ⟨t,ht,s,hs,he,hn⟩ := max35 U v u a b h
  exact splitAt35 U v u a b t s ht hs he hn

theorem root_35_3 : type_of% @IGBlueprint.n35_3 := by
  intro K w hK hw U x y f hf
  have h0 : 0 < K := lt_trans (by norm_num) hK
  have hg := IGBlueprint.Lib.N5_4.fieldGraph_graphPath h0 hw.1.1
  have hi : ∀ u ∈ H, Inside35 K w f u := by
    intro u hu
    have ha := circular35 K w hK hw u hu
    have hv := (reader35 K h0).2 (w.diskConstant K u) (w.circular K u) ha.1
    have hd := diskPair35 K w hK hw u hu ha hv
    have ht : -2 < (w.circular K u).total := by
      rw [ha.2.1]
      linarith
    exact interior35 K w hK U x y f hf u hu ha hd
      (n35_2 K 0 (w.diskConstant K u) (w.circular K u) h0 ha.1 ht)
  have hb : ∀ e, e ≠ 0 → boundaryGraph K w e := by
    intro e he
    obtain ⟨hl,hm⟩ := polePair35 K w hK hw e he
    exact ⟨hl,IGBlueprint.Lib.N5_4.fieldGraph_graphPath h0 hl.1,hm⟩
  refine ⟨hg,hi,hb,?_⟩
  intro v hv u hu hne
  filter_upwards [advance35 K w hK hw U x y f hf hg hi hb v u hv hu hne] with h hh
  exact close35 U (f v) (f u) _ _ hh

end IGBlueprint.Lib.N35_3

open Lean Elab Command in
/-- `#leftovers T`: every declaration under `T` that contains `sorry` itself, and every non-standard axiom. -/
elab "#leftovers " n:ident : command => do
  let env ← getEnv
  let c ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
  let mut seen : NameSet := ({} : NameSet).insert c
  let mut st : Array Name := #[c]
  let mut out : Array Name := #[]
  let mut blind : Array Name := #[]
  while !st.isEmpty do
    let m := st.back!
    st := st.pop
    let some ci := env.find? m | continue
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound, ``sorryAx].contains m do out := out.push m
    if let .thmInfo t := ci then
      if t.value.hasSyntheticSorry then blind := blind.push m
    let used := ci.getUsedConstantsAsSet
    if used.contains ``sorryAx then out := out.push m
    for u in used do
      unless seen.contains u do
        seen := seen.insert u
        st := st.push u
  logInfo m!"LEFTOVERS {c}: {out.size} open, {seen.size} constants seen\n{"\n".intercalate (out.toList.map toString)}\nERRORS {blind.toList}"

#leftovers IGBlueprint.Lib.N35_3.root_35_3
