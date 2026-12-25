import MoT.S13C0
import MoT.S15O1C
import MoT.S15B3J1
import MoT.SrfOpen

/-!
# Section 15, the join, part G: the pieces of the two sides are all the components; properties which hold in all beads

Used: 15.J1, 12.G, 13.C0.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk15

open MoT.Anc

/-! ## Properties of the curve hold in all beads -/

/-- What holds for almost every chord holds, almost surely, for the chords in all beads of a chain with independent chords. -/
theorem ae_curves {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {Q : Curve → Prop}
    (hQ : ∀ᵐ c ∂adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2), Q c) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → RawChain HField} {c : Ω → ℕ → Fin 1 → Curve}
    (hc : HasLawOn P (fun ω => (X ω, c ω))
      ((P.map X).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))))) :
    ∀ᵐ ω ∂P, ∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → Q (e 0) := by
  obtain ⟨G, hG, hGm, hGQ⟩ := hQ.exists_measurable_mem
  have h1 : ∀ᵐ e ∂asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))), e 0 ∈ G := by
    rw [asProb_adjLaw hγ h₁ h₂]; exact S15O1.ae_oneCurve hGm hG
  have h2 : ∀ i, ∀ᵐ ω ∂P, c ω i 0 ∈ G := fun i => by
    have h3 : ∀ᵐ e ∂Measure.infinitePi fun _ : ℕ => asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))), e i 0 ∈ G :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ => asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))) i).quasiMeasurePreserving.ae h1
    have h4 : ∀ᵐ p ∂(P.map X).prod (Measure.infinitePi fun _ : ℕ => asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2)))), p.2 i 0 ∈ G :=
      Measure.quasiMeasurePreserving_snd.ae h3
    rw [← hc.2] at h4
    exact ae_of_ae_map hc.1 h4
  filter_upwards [ae_all_iff.2 h2] with ω hω i l h e he
  obtain ⟨q, -, hq⟩ := Option.map_eq_some_iff.1 he
  cases hq
  exact hGQ _ (hω i)

/-- The same for the cut wedge. -/
theorem ae_curves_wedge {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {Q : Curve → Prop}
    (hQ : ∀ᵐ c ∂adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2), Q c) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) → Q (c 0) := by
  obtain ⟨G, hG, hGm, hGQ⟩ := hQ.exists_measurable_mem
  have h1 : ∀ᵐ e ∂asProb (oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))), e ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' G := by
    rw [asProb_adjLaw hγ h₁ h₂]; exact S15O1.ae_oneCurve hGm hG
  exact (S15O1.ae_beads (γ := γ) (W := W₁ + W₂) (hGm.preimage (measurable_pi_apply 0)) h1).mono
    fun r hr i l h c hi => hGQ _ (hr i l h c hi)

/-- What holds for the fields of almost every wedge holds for the fields of the cut wedge. -/
theorem ae_fields_wedge {γ W₁ W₂ : ℝ} {Q : HField → Prop}
    (hQ : ∀ᵐ r ∂rawWedge γ (W₁ + W₂), ∀ i l h, r i = some (l, h) → Q h) :
    ∀ᵐ r ∂cutWedge γ W₁ W₂, ∀ i l h c, r i = some (l, h, c) → Q h := by
  have hf : Measurable (forget (U := hWin) (n := 1)) := RawChain.measurable_map measurable_fst
  have e : (cutWedge γ W₁ W₂).map forget = rawWedge γ (W₁ + W₂) := by
    unfold cutWedge rawDecorated
    rw [Measure.map_map hf S15O1.measurable_attach]
    have : forget ∘ attach = (Prod.fst : RawChain HField × (ℕ → Fin 1 → Curve) → _) := by
      funext p; funext i; simp [forget, attach, RawChain.map, Function.comp_def]
    rw [this, Measure.map_fst_prod, measure_univ, one_smul]
  rw [← e] at hQ
  filter_upwards [ae_of_ae_map hf.aemeasurable hQ] with r hr i l h c hi
  exact hr i l h (by simp [forget, RawChain.map, hi])

/-- 12.G in all beads. -/
theorem ae_geom {γ W₁ W₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) :
    ∀ᵐ c ∂adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2), S12G.ChordGeom (γ ^ 2) (fun s => s.select (W₁ - 2) (W₂ - 2)) c :=
  (S12G.chord_geometry ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩ (by linarith) (by linarith)).1

/-! ## The walls of the two sides -/

theorem wall_inner (s : Side) (c : Fin 1 → Curve) : walls (sideOf s) c s.opp = c 0 := by
  cases s <;> simp [walls, sideOf, Side.opp, Side.select]

theorem wall_outer (s : Side) (c : Fin 1 → Curve) : walls (sideOf s) c s = rayCurve s := by
  cases s <;> simp [walls, sideOf, Side.select]

theorem ray_not_half (s : Side) {z : Sph} (hz : z ∈ (rayCurve s).trace) : z ∉ half := by
  obtain ⟨u, hu, rfl⟩ := hz
  obtain ⟨ψ, -, h⟩ := Lib.N29_7Fin.run_ofFun (Lib.N14_1.continuousOn_rayFun s) (S13C0.rayFun_inj s)
  rw [S13C0.rayCurve_ofFun, h u hu]
  unfold Lib.N14_1.rayFun
  split_ifs
  · exact (Lib.N4_5B.realPt_mem_frontier _).2
  · exact Lib.N1_1.pole_not_mem_half

/-- The complement of the two walls of a side is the complement of the chord. -/
theorem compl_walls (s : Side) (c : Fin 1 → Curve) :
    half \ ((walls (sideOf s) c .left).trace ∪ (walls (sideOf s) c .right).trace) = half \ (c 0).trace := by
  ext z
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => h2 ?_⟩
    rw [← wall_inner s c] at h
    cases s
    exacts [Or.inr h, Or.inl h]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun h => ?_⟩
    have h3 : z ∈ (walls (sideOf s) c s.opp).trace ∨ z ∈ (walls (sideOf s) c s).trace := by
      cases s
      exacts [h.symm, h]
    rw [wall_inner, wall_outer] at h3
    exact h3.elim h2 fun h => ray_not_half s h h1

/-- One piece of a side of a chord: a component of the complement, its chart, the inner bank on the chord and the outer one on the line. -/
theorem piece_geom {s : Side} {c : Fin 1 → Curve} {p : Piece} (hp : IsPiece half (walls (sideOf s) c) p) :
    IsComp (half \ (c 0).trace) p.U ∧ IsUniformization p.F half p.U ∧ ContinuousOn p.F (closure half) ∧ p.F '' half = p.U ∧
      (∀ x > 0, p.F (realPt (s.opp.sign * x)) = (c 0).run (p.u s.opp x)) ∧
      ∀ x > 0, p.F (realPt (s.sign * x)) ∈ frontier half := by
  have h1 := (hp.2 s).1.1
  refine ⟨compl_walls s c ▸ hp.1, h1.1, h1.2, h1.1.2.2.1.image_eq, fun x hx => ?_, fun x hx => ?_⟩
  · have := (hp.2 s.opp).2.2.2.2.2.2.2 x hx
    rwa [wall_inner] at this
  · obtain ⟨ha, -, hb, -, -, hu, h⟩ := (hp.2 s).2
    have hm : p.u s x ∈ Ioo (p.a s) (p.b s) := hu ▸ mem_image_of_mem _ hx
    obtain ⟨y, -, hy⟩ := S13C0.ray_run s
    rw [h x hx, wall_outer, (hy _ ⟨ha.trans_lt hm.1, hm.2.trans_le hb⟩).2]
    rw [frontier, S13C0.isOpen_half.interior_eq]
    exact Lib.N4_5B.realPt_mem_frontier _

/-- Two components with a common point are equal. -/
theorem comp_eq_of_mem {A U V : Region} (hU : IsComp A U) (hV : IsComp A V) {z : Sph} (h1 : z ∈ U) (h2 : z ∈ V) : U = V := by
  obtain ⟨x, -, rfl⟩ := hU
  obtain ⟨y, -, rfl⟩ := hV
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

/-! ## The two sides contain all components -/

/-- **The two sides contain all components, each once.** -/
theorem pieces_unique {γ k : ℝ} {ws : Side → ℝ} {r : RawChain (Dec hWin 1)} {d : Side → CutData} (hd : IsCut γ r d) {i : ℕ} {l : ℝ}
    {h : HField} {c : Fin 1 → Curve} (hi : r i = some (l, h, c)) (hc : S12G.ChordGeom k ws (c 0)) {U : Region}
    (hU : IsComp (half \ (c 0).trace) U) :
    ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  have ec : (fun _ : Fin 1 => c 0) = c := funext fun j => by rw [Subsingleton.elim j 0]
  obtain ⟨s, ⟨p, hp, hpU⟩, hs⟩ := MoT.S15B3.comp_one_side hc hU
  rw [ec] at hp hs
  obtain ⟨m, hm, hmi, hmU⟩ := (hd s).2.2.1 i l h c hi p hp
  refine ⟨(s, m), ⟨hm, hmi, hmU.trans hpU⟩, ?_⟩
  rintro ⟨s', m'⟩ ⟨h1, h2, h3⟩
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 h1
  obtain ⟨l₂, k₂, c₂, hr, hp', -⟩ := (hd s').1 m' l' g hg
  rw [show (d s').idx m' = i from h2, hi] at hr
  cases hr
  obtain rfl : s' = s := hs s' ⟨_, hp', h3⟩
  exact congrArg (Prod.mk s') ((hd s').2.1 m' m h1 hm (h2.trans hmi.symm) (h3.trans (hmU.trans hpU).symm))

/-- There is a component. -/
theorem exists_comp {k : ℝ} {ws : Side → ℝ} {c : Curve} (hc : S12G.ChordGeom k ws c) : ∃ U, IsComp (half \ c.trace) U := by
  have h1 : ∃ A, S12G.OnSide c .left A := by
    rcases le_or_gt (avoid k) (ws .left) with h | h
    · exact (hc.one .left h).2.1.exists
    · exact (hc.many .left h).1.nonempty
  obtain ⟨A, p, hp, -, -⟩ := h1
  obtain ⟨z, hz, -⟩ := hp.2.2.2.1
  exact ⟨_, pt z, ⟨⟨z, hz.1, rfl⟩, hz.2⟩, rfl⟩

end MoT.Sk15
