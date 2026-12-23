import IGBlueprint.Lib.Stm35_3
import IGBlueprint.S35Fusion
import IGBlueprint.Lib.N35_3Sums
import IGBlueprint.Lib.N35_3Circular
import IGBlueprint.Lib.N35_3PoleField
import IGBlueprint.Lib.N35_3PolePush
import IGBlueprint.Lib.N35_3DiskField
import IGBlueprint.Lib.N35_3DiskPush
import IGBlueprint.Lib.N35_3Lower
import IGBlueprint.Lib.N35_3BaseRead
import IGBlueprint.Lib.N35_3BuildRead
import IGBlueprint.Lib.N35_3Transfer
import IGBlueprint.Lib.N35_3PhysicalLimit
import IGBlueprint.Lib.N35_3Max
import IGBlueprint.Lib.N35_3SplitAt
import IGBlueprint.Lib.N35_3MenuTurn
import IGBlueprint.Lib.N35_3FinRoot
import IGBlueprint.Lib.N35_3FinDetPole
import IGBlueprint.Lib.N35_3FinDetClrB

/-!
# Node 35.3: the assembly
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N35_3

theorem polePair35 (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (e : ℝ) (he : e ≠ 0) :
    (w.retarget K e).legal ∧
    HasLawOn (w.field K) (fun h => ((boundaryTarget K w e h).map (targetMap (-e)),
      targetField K e h)) (paired K (w.retarget K e)) := by
  have hl := sums35 K w hK hw e he
  exact ⟨hl, polePush35 K w (by linarith) e he hl (poleField35 K w hK hw e he hl)⟩

theorem reader35 (K : ℝ) (hK : 0 < K) :
    Measurable (jointDisk K 0) ∧ ∀ (C : ℝ) (a : CircleWord), a.legal →
      DiskVersion K 0 C a (fun h => jointDisk K 0 ((C,a),h)) := by
  obtain ⟨G,hm,hb⟩ := baseRead35 K hK
  unfold jointDisk
  exact Classical.epsilon_spec (buildRead35 K G hm hb (lower35 K hK))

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

theorem advance35 (hdd : DiskDisk35) (hcd : ChordDisk35) (K : ℝ) (w : Word) (hK : 4 < K) (hw : w.branching K)
    (U : Region) (x y : Sph) (f : SphereMap) (hf : StripChart f U x y)
    (hg : FieldGraph K w (graphPath K w))
    (hi : ∀ u ∈ H, Inside35 K w f u)
    (hb : ∀ e, e ≠ 0 → boundaryGraph K w e)
    (v u : Sph) (hv : v ∈ closure half) (hu : u ∈ closure half) (hne : u ≠ v) :
    ∀ᵐ h ∂w.field K, Advance35 U (f v) (f u)
      ((targetBranch K w v h).map f) ((targetBranch K w u h).map f) := by
  obtain ⟨M,hM⟩ := menu35_of_disks hdd hcd K w hK hw U x y f hf hg hi hb v u hv hu hne
  filter_upwards [hM] with h hh
  exact advanceFrom35 M U (f v) (f u) _ _ h hh.1 hh.2.1 hh.2.2.1 hh.2.2.2

theorem close35 (U : Region) (v u : Sph) (a b : Curve) (h : Advance35 U v u a b) :
    agreeToSplit U v u a b := by
  obtain ⟨t,ht,s,hs,he,hn⟩ := max35 U v u a b h
  exact splitAt35 U v u a b t s ht hs he hn

/-- **Node 35.3**, from the two statements on two branches of one field. -/
theorem n35_3_of_disks (hdd : DiskDisk35) (hcd : ChordDisk35) : Stm.n35_3 := by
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
  filter_upwards [advance35 hdd hcd K w hK hw U x y f hf hg hi hb v u hv hu hne] with h hh
  exact close35 U (f v) (f u) _ _ hh

/-- **Node 35.3**, from the two cap pieces. -/
theorem n35_3_of_caps (h1 : CapFollow35) (h2 : ChordCapFollow35) : Stm.n35_3 :=
  n35_3_of_disks (diskDisk35_of h1) (chordDisk35_of cutParamPole35 clearancePole35 h2)

/-- **Node 35.3**, from one short step for two interior targets and the cap piece for the chordal graph. -/
theorem n35_3_of (h1 : Step35) (h2 : ChordCapFollow35) : Stm.n35_3 :=
  n35_3_of_caps (capFollow35_of cutOrder35 h1) h2

end IGBlueprint.Lib.N35_3
