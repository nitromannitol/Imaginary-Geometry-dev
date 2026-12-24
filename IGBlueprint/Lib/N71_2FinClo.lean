import IGBlueprint.Lib.N71_2FinDet

/-!
# Node 71.2: the singular projection clock

`V` is the value of a cut (capacity or minus the logarithm of the conformal radius) at the target `u`. `Clk V u X`: along the path `X` to `u` the
value is a continuous increasing function `c` of the time, which reads almost every value at an interior tip in one fixed set of area zero.
`singular_clock`: then the value of the past of each filling which projects to `X` has a singular Stieltjes measure in the area time.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory Filter Topology
open scoped ENNReal

namespace IGBlueprint.Lib.N71_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Past Sv Prj)
open IGBlueprint.Lib.N17_3Fin (Clocked clocked_fun)

local notation "I" => unitInterval

/-- An initial part of a filling: a path from zero, which is constant or is in the open half-plane at a dense set of times. -/
structure Nc (B : Curve) : Prop where
  start : B.start = pt 0
  sub : B.trace ⊆ closure half
  dns : B.trace = {pt 0} ∨ I ⊆ closure {t | t ∈ I ∧ B.run t ∈ half}

/-- The path of the filling up to the area `t`, as in the node. -/
def areaPart (U : Window) (f : SphereMap) (A : Curve) (t : ℝ) :=
  Curve.ofFun fun s => InverseOn f (closure half) (areaPath U (A.map f) (s*t))

/-- **The clock of the path `X` to the target `u`.** -/
def Clk (V : Curve → ℝ) (u : Sph) (X : Curve) : Prop :=
  ∃ c : ℝ → ℝ, ContinuousOn c (Ico 0 1) ∧ MonotoneOn c (Ico 0 1) ∧
    (∃ Z ⊆ H, volume Z = 0 ∧ volume (c '' {r | r ∈ Ico (0 : ℝ) 1 ∧ X.run r ∉ pt '' Z}) = 0) ∧
    ∀ B, Nc B → u ∉ B.trace → ∀ r ∈ Ico (0 : ℝ) 1, Sv B.trace u = Sv (Past X r) u → V B = c r

section

variable {U : Window} {f : SphereMap} {A X : Curve} {L : ℝ} {p : ℝ → Sph} {θ : ℝ → ℝ}

theorem Timed.part_eq (h : Timed U f A L p θ) (t : ℝ) : areaPart U f A t = Curve.ofFun fun s => p (s * t) := by
  unfold areaPart; congr 1; funext s; exact h.inv _

theorem Timed.part_trace (h : Timed U f A L p θ) {t : ℝ} (ht : 0 ≤ t) : (areaPart U f A t).trace = p '' Icc 0 t := by
  rw [h.part_eq, N5_2.trace_ofFun (f := fun s => p (s * t)) (h.cont.comp (by fun_prop)).continuousOn]
  show (p ∘ fun s => s * t) '' Icc 0 1 = _
  rw [image_comp, image_mul_right_Icc zero_le_one ht, zero_mul, one_mul]

theorem Timed.part_nc (h : Timed U f A L p θ) (h0 : A.start = pt 0) {t : ℝ} (ht : t ∈ Icc 0 L) : Nc (areaPart U f A t) := by
  have hp0 : p 0 = pt 0 := by rw [← h.run 0 ⟨le_rfl, h.pos.le⟩, h.zero]; exact h0
  obtain ⟨φ, hφ⟩ := clocked_fun (q := fun s => p (s * t)) (h.cont.comp (by fun_prop)).continuousOn
  rw [← h.part_eq] at hφ
  have z0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_, ?_⟩
  · have := hφ.run 0 z0
    rw [N36_2Fin.Phy.clock_zero hφ] at this
    simp only [zero_mul, hp0] at this; exact this
  · rw [h.part_trace ht.1]; rintro _ ⟨s, -, rfl⟩; exact h.mem s
  rcases ht.1.eq_or_lt with rfl | ht0
  · left; rw [h.part_trace le_rfl, Icc_self, image_singleton, hp0]
  right
  intro r hr
  rw [Metric.mem_closure_iff]
  intro ε hε
  set x := max 0 (r - ε / 2) with hx
  set y := min 1 (r + ε / 2) with hy
  have hxr : x ≤ r := max_le hr.1 (by linarith)
  have hry : r ≤ y := le_min hr.2 (by linarith)
  have hxy : x < y := by
    rcases hr.2.eq_or_lt with e | hlt
    · exact (max_lt (by linarith) (by linarith)).trans_le hry
    · exact hxr.trans_lt (lt_min hlt (by linarith))
  have hxI : x ∈ I := ⟨le_max_left _ _, hxr.trans hr.2⟩
  have hyI : y ∈ I := ⟨hr.1.trans hry, min_le_left _ _⟩
  obtain ⟨s₁, hs₁, e₁⟩ := hφ.surj hxI
  obtain ⟨s₂, hs₂, e₂⟩ := hφ.surj hyI
  have h12 : s₁ < s₂ := by
    by_contra hle
    have := hφ.mono hs₂ hs₁ (not_lt.1 hle)
    rw [e₁, e₂] at this; linarith
  obtain ⟨q, hq, hqh⟩ := h.visit (s₁ * t) (s₂ * t) (mul_nonneg hs₁.1 ht.1) (by gcongr) ((mul_le_of_le_one_left ht.1 hs₂.2).trans ht.2)
  have hq1 : s₁ ≤ q / t := (le_div_iff₀ ht0).2 hq.1
  have hq2 : q / t ≤ s₂ := (div_le_iff₀ ht0).2 hq.2
  have hqI : q / t ∈ I := ⟨hs₁.1.trans hq1, hq2.trans hs₂.2⟩
  refine ⟨φ (q / t), ⟨hφ.maps hqI, ?_⟩, ?_⟩
  · rw [hφ.run _ hqI]
    show p (q / t * t) ∈ half
    rwa [div_mul_cancel₀ _ ht0.ne']
  · have h1 := hφ.mono hs₁ hqI hq1
    have h2 := hφ.mono hqI hs₂ hq2
    rw [e₁] at h1; rw [e₂] at h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [le_max_right 0 (r - ε / 2), min_le_right 1 (r + ε / 2)]

/-- The values of a monotone function on its flat pieces are countable. -/
theorem countable_flat {Q : ℝ → ℝ} {τ : ℝ} (hQ : MonotoneOn Q (Icc 0 τ)) :
    {v | ∃ s ∈ Icc 0 τ, ∃ u ∈ Icc 0 τ, s < u ∧ Q s = v ∧ Q u = v}.Countable := by
  set S := {v | ∃ s ∈ Icc 0 τ, ∃ u ∈ Icc 0 τ, s < u ∧ Q s = v ∧ Q u = v}
  choose! s hs u hu hsu e1 e2 using fun v (hv : v ∈ S) => hv
  have hinj : InjOn s S := fun v hv w hw e => by rw [← e1 v hv, ← e1 w hw, e]
  refine countable_of_injective_of_countable_image hinj ?_
  let y : ℝ → ℝ := fun x => u (Q x)
  have hy : ∀ v ∈ S, y (s v) = u v := fun v hv => by show u (Q (s v)) = _; rw [e1 v hv]
  refine Set.PairwiseDisjoint.countable_of_Ioo (y := y) ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩ hne
    refine disjoint_left.2 fun x hx hx' => ?_
    simp only [hy v hv, hy w hw] at hx hx'
    have hxI : x ∈ Icc 0 τ := ⟨(hs v hv).1.trans hx.1.le, hx.2.le.trans (hu v hv).2⟩
    have k1 : Q x = v := le_antisymm ((hQ hxI (hu v hv) hx.2.le).trans_eq (e2 v hv)) ((e1 v hv).ge.trans (hQ (hs v hv) hxI hx.1.le))
    have k2 : Q x = w := le_antisymm ((hQ hxI (hu w hw) hx'.2.le).trans_eq (e2 w hw)) ((e1 w hw).ge.trans (hQ (hs w hw) hxI hx'.1.le))
    exact hne (by rw [← k1, ← k2])
  · rintro _ ⟨v, hv, rfl⟩
    rw [hy v hv]; exact hsu v hv

/-- Before the target. -/
theorem Timed.before (h : Timed U f A L p θ) {u : Sph} {t : ℝ}
    (ht : t ∈ Ioo 0 (sInf {t ∈ Icc 0 (areaLength U) | areaPath U (A.map f) t = f u})) :
    t < L ∧ u ∉ p '' Icc 0 t := by
  set S := {t ∈ Icc 0 (areaLength U) | areaPath U (A.map f) t = f u} with hS
  have hb : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  rcases S.eq_empty_or_nonempty with e | ⟨x, hx⟩
  · rw [e, Real.sInf_empty] at ht; exact absurd (ht.1.trans ht.2) (lt_irrefl _)
  have htL : t < L := ht.2.trans_le ((csInf_le hb hx).trans (hx.1.2.trans_eq h.len))
  refine ⟨htL, ?_⟩
  rintro ⟨s, hs, e⟩
  have hsS : s ∈ S := ⟨⟨hs.1, (hs.2.trans htL.le).trans_eq h.len.symm⟩, by rw [h.path, e]⟩
  exact absurd (csInf_le hb hsS) (not_le.2 (hs.2.trans_lt ht.2))

/-- **The projection clock is singular in the area time.** -/
theorem singular_clock (h : Timed U f A L p θ) (h0 : A.start = pt 0) {u : Sph} (hu : u ∈ closure half)
    (hu0 : u ≠ pt 0) (huA : u ∈ A.trace) (hX : A.projectsTo half u X) {V : Curve → ℝ} (hV : Clk V u X) :
    ∀ t ∈ Ioo 0 (sInf {t ∈ Icc 0 (areaLength U) | areaPath U (A.map f) t = f u}),
      ∃ F : StieltjesFunction ℝ, EqOn F (fun t => V (areaPart U f A t)) (Icc 0 t) ∧
        (F.measure.restrict (Ioo 0 t)).MutuallySingular volume := by
  intro t ht
  obtain ⟨htL, hut⟩ := h.before ht
  obtain ⟨Q, P⟩ := (N36_2Fin.projects_iff huA (h0 ▸ hu0)).1 hX
  set τ := A.firstTime {u}
  obtain ⟨c, hc, hcm, ⟨Z, hZH, hZ0, hZ⟩, hcV⟩ := hV
  have hsub : ∀ {s}, s ∈ Icc 0 t → s ∈ Icc 0 L := fun hs => ⟨hs.1, hs.2.trans htL.le⟩
  have hus : ∀ s ∈ Icc 0 t, u ∉ Past A (θ s) := fun s hs hm => by
    rw [h.past s (hsub hs)] at hm
    exact hut (image_mono (Icc_subset_Icc_right hs.2) hm)
  have hθτ : ∀ s ∈ Icc 0 t, θ s ∈ Ico 0 τ := fun s hs => by
    refine ⟨(h.maps (hsub hs)).1, not_le.1 fun hle => hus s hs ?_⟩
    exact P.at_ ▸ N36_2Fin.mem_past A P.pos.le hle
  have hθτ' : ∀ s ∈ Icc 0 t, θ s ∈ Icc 0 τ := fun s hs => Ico_subset_Icc_self (hθτ s hs)
  have hQ1 : ∀ s ∈ Icc 0 t, Q (θ s) ∈ Ico (0 : ℝ) 1 := fun s hs => by
    have h1 := P.mapsQ (hθτ' s hs)
    refine ⟨h1.1, lt_of_le_of_ne h1.2 fun e => ?_⟩
    have h2 := P.sv _ (hθτ' s hs)
    rw [e, N36_2Fin.sv_empty (C := Past X 1) (P.fin ▸ N36_2Fin.mem_past X zero_le_one le_rfl)] at h2
    have h3 := (N36_2Fin.exists_cell (N36_2Fin.isClosed_past A (θ s)) hu (hus s hs)).nonempty
    rw [h2] at h3; exact not_nonempty_empty h3
  have hC : ∀ s ∈ Icc 0 t, V (areaPart U f A s) = c (Q (θ s)) := fun s hs => by
    have e : (areaPart U f A s).trace = Past A (θ s) := by rw [h.part_trace hs.1, h.past s (hsub hs)]
    refine hcV _ (h.part_nc h0 (hsub hs)) ?_ _ (hQ1 s hs) ?_
    · rw [e]; exact hus s hs
    · rw [e]; exact P.sv _ (hθτ' s hs)
  have hθm : MonotoneOn θ (Icc 0 t) := h.mono.mono fun s hs => hsub hs
  have hQm : MonotoneOn (fun s => Q (θ s)) (Icc 0 t) := fun a ha b hb hab => P.mono (hθτ' a ha) (hθτ' b hb) (hθm ha hb hab)
  have hQc : ContinuousOn (fun s => Q (θ s)) (Icc 0 t) := P.contQ.comp (h.contθ.mono fun s hs => hsub hs) hθτ'
  have hE : volume (Ioo 0 t ∩ p ⁻¹' (pt '' Z)) = 0 :=
    measure_mono_null (inter_subset_inter_left _ fun s hs => hsub (Ioo_subset_Icc_self hs)) (h.null Z hZH hZ0)
  refine singular_of ht.1 ((hc.comp hQc hQ1).congr hC) (fun a ha b hb hab => ?_) hE ?_
  · show V _ ≤ V _
    rw [hC a ha, hC b hb]; exact hcm (hQ1 a ha) (hQ1 b hb) (hQm ha hb hab)
  · have hfl := (countable_flat P.mono).image c
    refine measure_mono_null (t := c '' {r | r ∈ Ico (0 : ℝ) 1 ∧ X.run r ∉ pt '' Z} ∪ c '' _) ?_ (measure_union_null hZ (hfl.measure_zero volume))
    rintro _ ⟨s, ⟨hs, hsE⟩, rfl⟩
    have hs' := Ioo_subset_Icc_self hs
    simp only [hC s hs']
    by_cases hflat : ∃ a ∈ Icc 0 τ, ∃ b ∈ Icc 0 τ, a < θ s ∧ θ s < b ∧ Q a = Q b
    · obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := hflat
      refine Or.inr (mem_image_of_mem c ⟨a, ha, b, hb, h1.trans h2, ?_, ?_⟩)
      · exact le_antisymm (P.mono ha (hθτ' s hs') h1.le) (h3 ▸ P.mono (hθτ' s hs') hb h2.le)
      · exact le_antisymm (h3 ▸ P.mono ha (hθτ' s hs') h1.le) (P.mono (hθτ' s hs') hb h2.le)
    · refine Or.inl (mem_image_of_mem c ⟨hQ1 s hs', ?_⟩)
      rw [← P.run _ (hθτ' s hs') fun a ha b hb h1 h2 h3 => hflat ⟨a, ha, b, hb, h1, h2, h3⟩, h.run s (hsub hs')]
      exact hsE

end

end IGBlueprint.Lib.N71_2Fin
