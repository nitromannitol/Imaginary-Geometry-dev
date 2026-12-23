import IGBlueprint.Lib.N30_5FinDefs
import IGBlueprint.Lib.N30_4FinJoiG
import IGBlueprint.Lib.N30_3FinJn

/-!
# Node 30.5, `FamilyLaw`: the runs which stop all rays at the successive exits

`exr d h γ k`: the request number `l < k` stops the ray `l % n` at its exit number `l / n`. These runs are geometric and
compact (`exr_geo`) and prolong each other (`exr_prefix`). `exAdv`: the stages with all exits up to the number `j`.
`plates_eq`: their plates are the finite pieces of the complete rays. `J_eq`: the integers at the first exits are those of
the complete rays.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N30_5FinFam

open IGBlueprint IGBlueprint.Lib.N22_1Fin IGBlueprint.Lib.N25_1Fin IGBlueprint.Lib.N30_2Rec IGBlueprint.Lib.N30_2Meas
  IGBlueprint.Lib.N30_3Fin
  IGBlueprint.Lib.N30_3FinAdv IGBlueprint.Lib.N30_3FinTd IGBlueprint.Lib.N30_4Fin IGBlueprint.Lib.N30_4FinJoi
  IGBlueprint.Lib.N30_5Fin

variable {n m : ℕ} {Ω : Type} {d : Survey n}

/-- The time of the exit number `k` of the ray `i`. -/
def et (d : Survey n) (g : Fin n → Ray) (i : Fin n) (k : ℕ) : ℝ := Ray.endTime (around d.b.U (d.z i)) (g i) k

theorem ex_eq_et {g : Fin n → Ray} {i : Fin n} (h : Rg d.p (around d.b.U (d.z i)) (g i)) (k : ℕ) :
    ex d.b.U d.z (fun k i => exhauster (around d.b.U (d.z i)) k) g i k = et d g i k := by
  have hW := (h.ex.1 k).1
  show xt _ _ _ = _
  rw [← xt_eq h hW, h.stop_eq hW.1 hW.2.2 Subset.rfl, (h.cons k).1.2.2]
  rfl

theorem et_mono {g : Fin n → Ray} {i : Fin n} (h : Rg d.p (around d.b.U (d.z i)) (g i)) : Monotone (et d g i) := by
  intro j k hjk
  have h1 := (h.adm k).exitTime_restrict (h.ex.1 j).1.1 (exhausts_mono h.ex hjk)
  rw [consistent_read h.ex h.cons h.adm hjk] at h1
  show (g i j).exitTime _ ≤ (g i k).exitTime _
  rw [h1]
  exact (h.adm k).le_exit (h.ex.1 j).1.1 (exhausts_mono h.ex hjk)

/-- What is seen at an exit is the finite piece of the ray. -/
theorem sn_et {g : Fin n → Ray} {i : Fin n} (h : Rg d.p (around d.b.U (d.z i)) (g i)) (k : ℕ) :
    Sn d.b.U (d.z i) (g i) (et d g i k) = (Ray.geometry d.b.U (d.z i) (g i) k).finiteTrace := by
  rw [h.geometry_trace]
  exact sn_level h le_rfl

variable [NeZero n]

/-- The label of the request number `l`. -/
def lb' (n : ℕ) [NeZero n] (l : ℕ) : Fin n := ⟨l % n, Nat.mod_lt _ (NeZero.pos n)⟩

/-- **The run of the first `k` exits**, ordered by the number of the exit and then by the label. -/
def exr (d : Survey n) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) (k : ℕ) : SurveyRun d k Ω :=
  ⟨h, γ, fun x l => ⟨lb' n l, .cut (et d (γ x) (lb' n l) (l / n)), false⟩⟩

variable {h : Ω → Fld d.b.U} {γ : Ω → Fin n → Ray} {x : Ω}

theorem exr_succ (k : ℕ) : exr d h γ (k + 1) =
    snocRun (exr d h γ k) (fun _ => lb' n k) fun x => .cut (et d (γ x) (lb' n k) (k / n)) := by
  unfold snocRun
  refine congrArg (SurveyRun.mk h γ) (funext fun x => funext fun l => ?_)
  refine Fin.lastCases ?_ (fun l => ?_) l
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

theorem exr_prefix {a b : ℕ} (hab : a ≤ b) (x : Ω) :
    (List.ofFn ((exr d h γ a).s x)).IsPrefix (List.ofFn ((exr d h γ b).s x)) := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ b _ ih =>
    refine ih.trans ?_
    rw [exr_succ]
    show _ <+: List.ofFn (Fin.snoc ((exr d h γ b).s x) _ : Schedule n (b + 1))
    rw [ofFn_snoc]
    exact List.prefix_append _ _

section Meas

variable [MeasurableSpace Ω] {P : Measure Ω}

/-- **An exit is a known cut.** -/
theorem kn_exit {r : SurveyRun d m Ω} (hs : d.samples P r.h r.γ) (hr : AEMeasurable r.Z P) (i : Fin n) (k : ℕ) :
    Kn P r (fun _ => i) fun x => .cut (et d (r.γ x) i k) := by
  have hrg := (N30_2FinG.ae_rays hs).2
  have hP : IsProbabilityMeasure P := hs.2.2.2.2.1
  obtain ⟨x₀, hx₀⟩ := hrg.exists
  refine ⟨⟨hr, fun _ => i, measurable_const, ae_of_all _ fun _ => rfl⟩, (Rd.const False).congr (ae_of_all _ fun x => ?_),
    fun t => ?_, ae_of_all _ fun x => ?_, ae_of_all _ fun x => ⟨k, le_rfl⟩⟩
  · show False ↔ RayCut.cut _ = .seed
    simp
  · refine (rd_exit (l := fun _ => i) (W := fun k i => exhauster (around d.b.U (d.z i)) k) hrg
      (fun k i => ((hx₀ i).ex.1 k).1) k t).congr ?_
    filter_upwards [hrg] with x hx
    show ex _ _ _ _ _ _ ≤ t ↔ Bef (.cut _) t
    rw [ex_eq_et (hx i)]
    simp [Bef, tcv]
  · simp

/-- **The runs of exits are geometric and compact.** -/
theorem exr_geo (hs : d.samples P h γ) : ∀ k, Geo P (exr d h γ k)
  | 0 => ⟨hs, ⟨aemeasurable_pi_iff.2 fun j => j.elim0, fun j => j.elim0⟩, ae_of_all _ fun _ j => j.elim0⟩
  | k + 1 => by
    have ih := exr_geo hs k
    rw [exr_succ]
    exact (kn_exit (r := exr d h γ k) hs ih.meas _ _).geo ih

/-- **The stages** with all exits up to the number `j`. -/
def exAdv (d : Survey n) (h : Ω → Fld d.b.U) (γ : Ω → Fin n → Ray) : Advances (exr d h γ n) :=
  ⟨fun j => n * (j + 1), fun j => (exr d h γ (n * (j + 1))).s⟩

end Meas

theorem exr_active {k : ℕ} (l : Fin k) : (exr d h γ k).active x l := by
  show RayCut.cut _ ≠ .seed
  simp

theorem lb_lt (i : Fin n) : lb' n i = i := Fin.ext (Nat.mod_eq_of_lt i.2)

/-- The request of the ray `i` at its exit number `k`. -/
theorem lb_block (i : Fin n) (k : ℕ) : k * n + i < n * (k + 1) ∧ lb' n (k * n + i) = i ∧ (k * n + i) / n = k := by
  refine ⟨?_, Fin.ext ?_, ?_⟩
  · rw [Nat.mul_succ, Nat.mul_comm]; exact Nat.add_lt_add_left i.2 _
  · show (k * n + i) % n = i
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ (NeZero.pos n), Nat.div_eq_of_lt i.2, Nat.zero_add]

theorem exr_label (i : Fin n) : ((exr d h γ n).s x i).label = i := lb_lt i

/-- The finite piece of the ray `i` up to the exit number `k`. -/
def pc (d : Survey n) (g : Fin n → Ray) (k : ℕ) : Plates n := fun i => Sn d.b.U (d.z i) (g i) (et d g i k)

theorem exr_piece {k : ℕ} (l : Fin k) : (exr d h γ k).pieces x l = pc d (γ x) (l / n) (lb' n l) :=
  ite_eq_left (exr_active l)

omit [NeZero n] in
theorem pc_mono {g : Fin n → Ray} (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (g i)) (i : Fin n) :
    Monotone fun k => pc d g k i := fun _ k hjk => sn_mono (hg i) ⟨k, le_rfl⟩ (et_mono (hg i) hjk)

/-- **The plates of the stages** are the finite pieces. -/
theorem plates_eq [MeasurableSpace Ω] (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) :
    (exAdv d h γ).plates x = pc d (γ x) := by
  funext j i
  ext y
  rw [N30_3FinJn.mem_plates _ (exr_active i)]
  show (∃ l : Fin (n * (j + 1)), lb' n l = lb' n i ∧ y ∈ (exr d h γ (n * (j + 1))).pieces x l) ↔ _
  simp only [exr_piece, lb_lt]
  constructor
  · rintro ⟨l, hl, hy⟩
    rw [hl] at hy
    exact pc_mono hg i (Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul l.2)) hy
  · intro hy
    obtain ⟨h1, h2, h3⟩ := lb_block i j
    refine ⟨⟨j * n + i, h1⟩, h2, ?_⟩
    show y ∈ pc d (γ x) ((j * n + i) / n) (lb' n (j * n + i))
    rw [h2, h3]; exact hy

omit [NeZero n] in
/-- The stages of the complete rays are the finite pieces. -/
theorem stages_eq (hg : ∀ i, Rg d.p (around d.b.U (d.z i)) (γ x i)) : (famRun d h γ).stages x = pc d (γ x) := by
  funext j i
  unfold SurveyRun.stages famRun
  simp only [↓reduceIte]
  exact (sn_et (hg i) j).symm

/-! ### The integers -/

omit [NeZero n] in
theorem origin_first {m : ℕ} [NeZero m] (U : Window) (z : Fin n → ℂ) (g : Fin n → Ray) (s : Schedule n m)
    (hs : ∀ i, (s i).atCut ≠ .seed) :
    Request.origin U z g (List.ofFn s) = if U = ⊤ then (s 0).index U z g else 0 := by
  unfold Request.origin
  split_ifs with hU
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos m)).symm⟩
    rw [List.ofFn_succ, List.find?_cons_of_pos (by simpa using hs 0)]
  · rfl

omit [NeZero n] in
theorem index_full (i : Fin n) (b b' : Bool) (g : Fin n → Ray) :
    Request.index ⟨i, .cut (et d g i 0), b⟩ d.b.U d.z g = Request.index ⟨i, .full, b'⟩ d.b.U d.z g := by
  show (g i 0).index (min (et d g i 0) (et d g i 0)) = (g i 0).index (et d g i 0)
  rw [min_self]

/-- **The integers at the first exits** are those of the complete rays. -/
theorem J_eq : (famRun d h γ).J x = (exr d h γ n).J x := by
  have hidx : ∀ i, ((famRun d h γ).s x i).index d.b.U d.z (γ x) = ((exr d h γ n).s x i).index d.b.U d.z (γ x) := fun i => by
    show _ = Request.index ⟨lb' n i, .cut (et d (γ x) (lb' n i) (i / n)), false⟩ d.b.U d.z (γ x)
    rw [lb_lt, Nat.div_eq_of_lt i.2]
    exact (index_full i false false (γ x)).symm
  have hact : ∀ i, (famRun d h γ).active x i := fun i => by show RayCut.full ≠ .seed; simp
  have ho : (famRun d h γ).origin x = (exr d h γ n).origin x := by
    show Request.origin _ _ (γ x) _ = Request.origin _ _ (γ x) _
    rw [origin_first _ _ _ _ hact, origin_first _ _ _ _ exr_active, hidx]
  funext i
  show (if (famRun d h γ).active x i then Request.index _ _ _ (γ x) - _ else 0) =
    if (exr d h γ n).active x i then Request.index _ _ _ (γ x) - _ else 0
  rw [ite_eq_left (hact i), ite_eq_left (exr_active i), ho, hidx]

end IGBlueprint.Lib.N30_5FinFam
