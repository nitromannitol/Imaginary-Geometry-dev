import IGBlueprint.Lib.N40_4FinLse
import IGBlueprint.Lib.N40_4FinShf

/-!
# Node 40.4: the law of the state of a switched ray after its last change

`run_law`: on the event that all changes of the plan occur, the ray (with a suitable lift of the field) is described by
countably many pairs of a state and a field in the disk, and given the state the field has the law of the word of the state.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N40_4Fin
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N40_2Cor IGBlueprint.Lib.N40_2Rep
open IGBlueprint.Lib.N40_3Fin (turnSum Lst)
open IGBlueprint.Lib.N29_1 (cutExteriorField)

variable {p : Seed} {K θ : ℝ} {F : CircleWord → DiskField → Radial} {S : List (ℝ × ℤ)} {j : ℕ}

theorem Lw.pull {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}
    {X : Ω → St × DiskField} {T : Ω' → Ω} (h : Lw p S j P X) (hq : 0 < p.q) (hT : MeasurePreserving T P' P) :
    Lw p S j P' (X ∘ T) := by
  refine ⟨h.meas.comp hT.measurable, hT.quasiMeasurePreserving.ae h.good, fun A B hA hB => ?_⟩
  have h1 := h.law A B hA hB
  refine ((hT.measure_preimage ((h.meas.fst hA).inter (h.meas.snd hB)).nullMeasurableSet).trans h1).trans ?_
  obtain ⟨κ, hκ, hκe⟩ := exists_ker (p := p) hq
  have e1 : ∫⁻ ω in {ω | (X ω).1 ∈ A}, fieldLaw p (X ω).1.2.2.2.2 B ∂P = ∫⁻ ω in {ω | (X ω).1 ∈ A}, κ (X ω).1 B ∂P := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h.good] with ω ⟨e, he⟩
    rw [hκe _ he.ord]
  have e2 : ∫⁻ ω in {ω | ((X ∘ T) ω).1 ∈ A}, fieldLaw p ((X ∘ T) ω).1.2.2.2.2 B ∂P' =
      ∫⁻ ω in {ω | ((X ∘ T) ω).1 ∈ A}, κ ((X ∘ T) ω).1 B ∂P' := by
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hT.quasiMeasurePreserving.ae h.good] with ω ⟨e, he⟩
    exact (congrFun (congrArg _ (hκe _ he.ord)) B).symm
  rw [e1, e2]
  exact (hT.setLIntegral_comp_preimage (h.meas.fst hA) ((κ.measurable_coe hB).comp h.meas.fst)).symm

/-- The origin ray is the aligned lift of the ray of the reduced field. -/
theorem origin_of_aligned (hp : p.good) {f g : PlaneField} (hg : reduceField p.r (shift f (θ * p.σ)) = reduceField p.r g)
    (he : (planeVersion p (reduceField p.r g)).generated) {i : ℤ}
    (ha : ((planeVersion p (reduceField p.r g)).addIndex i).aligned p (shift f (θ * p.σ))) :
    originRay p θ f = (planeVersion p (reduceField p.r g)).addIndex i := by
  unfold originRay
  dsimp only
  rw [hg]
  have h1 := Classical.epsilon_spec (p := fun j => ((planeVersion p (reduceField p.r g)).addIndex j).aligned p
    (shift f (θ * p.σ))) ⟨i, ha⟩
  have hf := (N24_5Ray.atTip_of_generated he 0).1
  have h2 := N29_1.aligned_index_add (k := 0) hf (N21_2.seed_r_pos hp) ha (by
    rw [Int.cast_zero, zero_mul, N25_2Pin.shift_zero]; exact h1)
  rw [h2, add_zero]

/-- **The start of the run with its law.** -/
theorem start_law (hp : p.sector K) (hθ : θ ∈ strictAngles) (hF : Choice p F) (n : ℕ) :
    ∃ X : WPField p.r → St × DiskField, Lw p [(p.ρ, 1)] 0 (wpField p.r) X ∧
      ∀ᵐ x ∂wpField p.r, ∃ N : ℤ, Inv F p (shift x.rep (N * p.r)) [(p.ρ, 1)] 0 θ
        (HeldRay.start p (shift x.rep (N * p.r)) θ) (X x) ∧ (X x).1.2.2.2.1 = [] ∧ (X x).1.2.2.1 = -(n : ℝ) := by
  have hg := hp.2.2.1
  have hr := N21_2.seed_r_pos hg
  have hq : 0 < p.q := hg.1
  have hV := planeVersion_spec hg (sector_q_lt hp)
  obtain ⟨X, hX, hXe⟩ := start_ent hp hθ hF n
  have hs := stage_one (p := p) hθ
  have hN := (nul_from hs hp hF).union ((exists_fillset p).choose_spec.1 [(p.ρ, 1)] 0)
  have h1 := ae_start hp hθ hF hN n
  let T : WPField p.r → PlanePair p := fun x => (planeVersion p (x.raise (θ * p.σ)), x.raise (θ * p.σ))
  have hT : MeasurePreserving T (wpField p.r) (entrance p) := by
    have m1 : Measurable fun y : WPField p.r => (planeVersion p y, y) := hV.1.prodMk measurable_id
    have m2 := N29_1.measurable_modField_raise hr (θ * p.σ)
    refine ⟨m1.comp m2, ?_⟩
    rw [N29_2Closed.entrance_eq_map hg hV]
    conv_rhs => rw [← N29_1.wpField_map_raise hg (θ * p.σ)]
    rw [Measure.map_map m1 m2]; rfl
  refine ⟨X ∘ T, hX.pull hq hT, ?_⟩
  filter_upwards [hT.quasiMeasurePreserving.ae hXe, hT.quasiMeasurePreserving.ae h1,
    hT.quasiMeasurePreserving.ae (ae_generated hg), ae_filled hg (sector_q_lt hp) θ (-(n : ℝ))] with x ⟨i, l, ha, hxe⟩ h2 hgen ⟨_, hfil⟩
  obtain ⟨hs1, hs2, hs3, hs4⟩ := h2 i l ha
  -- the field in the frame
  obtain ⟨m, hm⟩ : ∃ m : ℤ, shift x.rep (θ * p.σ) = shift (x.raise (θ * p.σ)).rep (m * p.r) :=
    N21_2.reduce_eq_iff.1 (N21_2.reduce_rep hr (x.raise (θ * p.σ)))
  have hsh : shift (shift x.rep ((l - m : ℤ) * p.r)) (θ * p.σ) = shift (T x).2.rep (l * p.r) := by
    show _ = shift (x.raise (θ * p.σ)).rep (l * p.r)
    have e1 : shift (shift x.rep ((l - m : ℤ) * p.r)) (θ * p.σ) = shift (shift x.rep (θ * p.σ)) ((l - m : ℤ) * p.r) := by
      rw [N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_comm]
    rw [e1, hm, N25_2Pin.shift_shift]
    congr 1; push_cast; ring
  refine ⟨l - m, ?_⟩
  set g := shift x.rep ((l - m : ℤ) * p.r) with hgd
  have hred : reduceField p.r (shift g (θ * p.σ)) = reduceField p.r (shift x.rep (θ * p.σ)) := by
    refine N21_2.reduce_eq_iff.2 ⟨-(l - m), ?_⟩
    rw [hgd, N25_2Pin.shift_shift, N25_2Pin.shift_shift]
    congr 1; push_cast; ring
  have hor : originRay p θ g = (T x).1.addIndex i := origin_of_aligned hg hred hgen (by rw [hsh]; exact ha)
  set e := (T x).1.addIndex i with he
  have hx : (X ∘ T) x = (rayS p.ρ (-n) e, e.inDisk p (-n) (shift g (θ * p.σ))) := by
    rw [hsh]; exact hxe
  have hst : HeldRay.start p g θ = ⟨e, [], e.lifted p.ρ, θ, false⟩ := by
    unfold HeldRay.start; rw [hor]
  rw [hx, hst]
  have hxB : (rayS p.ρ (-n) e, e.inDisk p (-n) (shift g (θ * p.σ))) ∉ badF F [(p.ρ, 1)] 0 ∪ fillN p := by
    rw [hsh]; exact hs1
  refine ⟨⟨hs2, Ok.of_not subset_rfl hxB hs2.shp, ?_, ?_, rfl, rfl, rfl, fun u => ?_⟩, rfl, rfl⟩
  · show glued 0 e (-n) (F (e.lifted p.ρ (-n)) (e.inDisk p (-n) (shift g (θ * p.σ)))) = e
    rw [hsh]; exact ray_eq hs3
  · have h3 : cutExteriorField p e (-(n : ℝ)) (shift g (θ * p.σ)) =
        shift (cutExteriorField p (T x).1 (-(n : ℝ)) (shift x.rep (θ * p.σ))) ((l - m : ℤ) * p.r) := by
      show cutExteriorField p (T x).1 (-(n : ℝ)) (shift g (θ * p.σ)) = _
      rw [← cut_shift hgen, hgd, N25_2Pin.shift_shift, N25_2Pin.shift_shift, add_comm]
    obtain ⟨b, hb, hbe⟩ := hfil.shift ((l - m : ℤ) * p.r)
    show cutExteriorField p e (-(n : ℝ)) _ = restrictField punctured (e.inDisk p (-(n : ℝ)) (shift g (θ * p.σ)))
    rw [inDisk_eq hb (h3.trans hbe)]; exact h3.trans hbe
  · show e.lifted p.ρ (-n + u) = (F (e.lifted p.ρ (-n)) (e.inDisk p (-n) (shift g (θ * p.σ)))).atCut (e.lifted p.ρ (-n)) u
    rw [hsh]; exact (hs4 u).symm

/-- **The law of the state of a run after its last change.** -/
theorem run_law (hp : p.sector K) {u : StrictPlan} (hu : u.valid) :
    ∃ (κ : Type) (_ : Countable κ) (W : κ → Endl p (wpField p.r)), ∀ᵐ x ∂wpField p.r,
      ((run u p x.rep).done = false → ∃ k, x ∈ (W k).E) ∧
      ∀ k, x ∈ (W k).E → (run u p x.rep).done = false ∧ ∃ N : ℤ,
        Inv (fun a h => jointDisk p.q p.b ((p.C,a),h)) p (shift x.rep (N * p.r)) (W k).S (W k).j (W k).θ
          (run u p (shift x.rep (N * p.r))) ((W k).X x) ∧ Lst ((W k).X x).1 := by
  have hF : Choice p fun a h => jointDisk p.q p.b ((p.C,a),h) := choice_jointDisk hp.2.2.1.1
  set F : CircleWord → DiskField → Radial := fun a h => jointDisk p.q p.b ((p.C,a),h) with hFd
  have hprob : IsProbabilityMeasure (wpField p.r) := (N22_1Fin.isWPField_wpField (N21_3Fin.r_pos hp.2.2.1)).1
  obtain ⟨L, hL⟩ := exists_changes hu
  have hst := stage_one (p := p) hu.1
  choose X hX hXe using fun n => start_law (F := F) hp hu.1 hF n
  choose κ hκ W hW h0 using fun n => ends_law hF hp L _ _ _ (X n) univ hst (by simp [turnSum]) .univ
    (by rw [Measure.restrict_univ]; exact hX n)
  refine ⟨Σ n, κ n, inferInstance, fun k => W k.1 k.2, ?_⟩
  filter_upwards [ae_all_iff.2 hXe, ae_all_iff.2 h0, shiftStep K p u hp hu, start_turned hp u.first] with x h1 h2 h3 ⟨_, h3'⟩
  have hdone : ∀ N : ℤ, (run u p (shift x.rep (N * p.r))).done = (run u p x.rep).done := fun N => by rw [h3 N]; rfl
  have hrun : ∀ g, run u p g = runL F p g L (HeldRay.start p g u.first) := fun g => runF_eq (F := F) hL g
  have hT (N : ℤ) : (HeldRay.start p (shift x.rep (N * p.r)) u.first).done = false := rfl
  constructor
  · intro hd
    -- the time of the first change
    obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ N : ℤ, ∀ i ∈ L.head?, ∀ t,
        i.1.1 (HeldRay.start p (shift x.rep (N * p.r)) u.first).stages (HeldRay.start p (shift x.rep (N * p.r)) u.first).e
          = some t → -(n : ℝ) < t := by
      obtain ⟨n, -, hn⟩ := exists_early L (HeldRay.start p x.rep u.first) 0
      refine ⟨n, fun N i hi t ht => ?_⟩
      rw [h3' N] at ht
      have hpast : (turned N (HeldRay.start p x.rep u.first)).e.past t = (HeldRay.start p x.rep u.first).e.past t := by
        funext s
        refine Prod.ext ?_ rfl
        show cis (_ + N * fullTurn) = cis _
        unfold cis
        refine Complex.exp_eq_exp_iff_exists_int.2 ⟨N, ?_⟩
        unfold fullTurn; push_cast; ring
      obtain ⟨s, hs, hs'⟩ := (i.2.1.2.2 _ _ _ _ hpast).1 ⟨t, le_rfl, ht⟩
      exact (hn i hi s hs').trans_le hs
    obtain ⟨N, hN, h4, h5⟩ := h1 n
    obtain ⟨k, hk⟩ := (h2 n (mem_univ _) _ _ hN (fun h => absurd h4 h) (hT N)).1
      (fun i hi t ht => by rw [h5]; exact hn N i hi t ht) (by rw [← hrun, hdone]; exact hd)
    exact ⟨⟨n, k⟩, hk⟩
  · rintro ⟨n, k⟩ hk
    obtain ⟨N, hN, h4, h5⟩ := h1 n
    obtain ⟨a1, a2, a3⟩ := (h2 n (mem_univ _) _ _ hN (fun h => absurd h4 h) (hT N)).2 k hk
    rw [← hrun] at a1 a2
    exact ⟨by rw [← hdone N]; exact a1, N, a2, a3⟩

end IGBlueprint.Lib.N40_4Fin
