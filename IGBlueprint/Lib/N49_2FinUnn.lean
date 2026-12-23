import IGBlueprint.Lib.N49_2FinUni

/-!
# Node 49.2, step `UnionStep`: the proof

`Par`: a curve `G` with clocks `J n` such that `G` at the time `J n t` is `φ n (B n t)`, and `G` is in `U n` only at such times.
`exists_par`: it exists for nested cuts. `unionStep`: it has the clauses of the step.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical

namespace IGBlueprint.Lib.N49_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (NC run_iso cont once_of_times)
open IGBlueprint.Lib.N49_1Fin (Crd crd_of crd_eq openH pt_inj)

local notation "I" => unitInterval

variable {φ ψ : ℕ → SphereMap} {U V : ℕ → Region} {B : ℕ → Curve} {G : Curve} {J : ℕ → I → I}

/-- The union with its clocks. -/
structure Par (φ : ℕ → SphereMap) (U : ℕ → Region) (B : ℕ → Curve) (G : Curve) (J : ℕ → I → I) : Prop where
  mono : ∀ n, StrictMono (J n)
  cts : ∀ n, Continuous (J n)
  run : ∀ n t, G.run (J n t) = φ n ((B n).run t)
  mem : ∀ n (s : I), G.run s ∈ U n → ∃ t, J n t = s
  zero : G.run 0 = pt 0
  one : G.run 1 = pt 0
  cover : ∀ s : I, s ≠ 0 → s ≠ 1 → ∃ n t, J n t = s

theorem Nest.trace (h : Nest φ ψ U V B) (n : ℕ) : (B n).trace = closure half := (h.shape n).2.2.2.1

theorem Nest.run_mem (h : Nest φ ψ U V B) (n : ℕ) (t : I) : (B n).run t ∈ closure half := h.trace n ▸ ⟨t, t.2, rfl⟩

theorem Nest.mono (h : Nest φ ψ U V B) : ∀ {n m : ℕ}, n ≤ m → U n ⊆ U m := fun {n m} hnm => by
  induction m, hnm using Nat.le_induction with
  | base => exact subset_rfl
  | succ m _ ih =>
    refine ih.trans ?_
    rw [h.img m]
    rintro _ ⟨x, hx, rfl⟩
    exact (h.ext (m+1)).1.2.2.1.mapsTo (h.sub' m hx)

/-- **The union exists.** -/
theorem exists_par (h : Nest φ ψ U V B) : ∃ G J, Par φ U B G J := by
  have hblk := fun n => block_clock (h.sparse (n+1)) (h.sparse n) (h.trace n) (h.ext' n) (h.block n).1 (h.block n).2
  choose ι i1 i2 i3 i4 using hblk
  obtain ⟨J, j1, j2, j3, j4, j5⟩ := exists_tower i1 i2
  set γ : ℕ → I → Sph := fun n t => φ n ((B n).run t) with hγ
  have cγ : ∀ n, Continuous (γ n) := fun n =>
    (cont_chart (h.trace n) (h.ext n)).comp_continuous continuous_subtype_val fun t => t.2
  have eγ : ∀ n t, γ (n+1) (ι n t) = γ n t := fun n t => by
    show φ (n+1) ((B (n+1)).run (ι n t)) = _
    rw [i3, h.comp n _ (h.run_mem n t)]
  -- the paths are in `U n` only in the range of `J n`
  have out : ∀ n m, n ≤ m → ∀ t, γ m t ∈ U n → ∃ s, J n s = J m t ∧ γ n s = γ m t := fun n m hnm => by
    induction m, hnm using Nat.le_induction with
    | base => exact fun t _ => ⟨t, rfl, rfl⟩
    | succ m hm ih =>
      intro t ht
      have h1 : φ (m+1) ((B (m+1)).run t) ∈ U m := h.mono hm ht
      have h2 := half_of_img (h.ext (m+1)) (h.sub (m+1)) (h.run_mem (m+1) t) (h.mono (Nat.le_succ m) h1)
      rw [h.img m] at h1
      obtain ⟨y, hy, e⟩ := h1
      have h3 : y = (B (m+1)).run t := (h.ext (m+1)).1.2.2.1.injOn (h.sub' m hy) h2 e
      obtain ⟨s, hs⟩ := i4 m t (h3 ▸ hy)
      have h4 : γ m s = γ (m+1) t := by rw [← eγ, hs]
      obtain ⟨r, h5, h6⟩ := ih s (h4 ▸ ht)
      exact ⟨r, by rw [h5, ← hs, j3], h6.trans h4⟩
  have hO : ∀ O ∈ 𝓝 (pt 0), ∀ᶠ n in atTop, ∀ m, n ≤ m → ∀ t, J m t ∉ Icc (J n 0) (J n 1) → γ m t ∈ O := fun O hO => by
    obtain ⟨O', hO', hc, hsub⟩ := exists_mem_nhds_isClosed_subset hO
    filter_upwards [h.small O' hO'] with n hn m hm t ht
    refine hsub (hc.closure_subset_iff.2 subset_rfl (mem_closure_iff.2 fun N oN hN => ?_))
    have h1 : IsOpen {r : I | J m r ∉ Icc (J n 0) (J n 1) ∧ γ m r ∈ N} :=
      (isClosed_Icc.isOpen_compl.preimage (j2 m)).inter (oN.preimage (cγ m))
    obtain ⟨ε, hε, h2⟩ := Metric.isOpen_iff.1 h1 t ⟨ht, hN⟩
    obtain ⟨r, ⟨v, hv, hr⟩, h3⟩ := Metric.mem_closure_iff.1 ((h.sparse m).2 t.2) ε hε
    obtain ⟨hrI, hr'⟩ := run_of_times hr
    have h4 := h2 (show (⟨r, hrI⟩ : I) ∈ Metric.ball t ε by rw [Metric.mem_ball, Subtype.dist_eq, dist_comm]; exact h3)
    refine ⟨γ m ⟨r, hrI⟩, h4.2, hn ⟨h.sub m ?_, fun h5 => h4.1 ?_⟩⟩
    · show φ m ((B m).run r) ∈ U m
      rw [hr']; exact (h.ext m).1.2.2.1.mapsTo ⟨v, hv, rfl⟩
    · obtain ⟨s, h6, -⟩ := out n m hm _ h5
      rw [← h6]; exact ⟨(j1 n).monotone s.2.1, (j1 n).monotone s.2.2⟩
  have g0 : Tendsto (fun n => γ n 0) atTop (𝓝 (pt 0)) := h.init.congr fun n => by
    show φ n (pt 0) = φ n ((B n).run ((0 : I) : ℝ)); rw [← (h.shape n).1]; rfl
  have g1 : Tendsto (fun n => γ n 1) atTop (𝓝 (pt 0)) := h.fin.congr fun n => by
    show φ n pole = φ n ((B n).run ((1 : I) : ℝ)); rw [← (h.shape n).2.1]; rfl
  obtain ⟨g, cg, hg, e0, e1⟩ := glue j1 j2 j3 j4 j5 cγ eγ g0 g1 hO
  have cover : ∀ s : I, s ≠ 0 → s ≠ 1 → ∃ n t, J n t = s := fun s h0 h1 => by
    have l0 : (0 : I) < s := lt_of_le_of_ne s.2.1 h0.symm
    have l1 : s < 1 := lt_of_le_of_ne s.2.2 h1
    obtain ⟨n, h2, h3⟩ := ((j4.eventually (gt_mem_nhds l0)).and (j5.eventually (lt_mem_nhds l1))).exists
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) (j2 n).continuousOn ⟨h2.le, h3.le⟩
    exact ⟨n, t, ht⟩
  -- the path of the union
  set F : ℝ → Sph := fun s => g (projIcc 0 1 zero_le_one s) with hF
  have cF : Continuous F := cg.comp continuous_projIcc
  have eF : ∀ s : I, F s = g s := fun s => congrArg g (projIcc_val zero_le_one s)
  have nF : NC F := fun a ha b hb hab => by
    have h1 : (0 : ℝ) < (2*a+b)/3 := by linarith [ha.1]
    have h2 : (a+2*b)/3 < (1 : ℝ) := by linarith [hb.2]
    have m1 : (2*a+b)/3 ∈ I := ⟨h1.le, by linarith⟩
    have m2 : (a+2*b)/3 ∈ I := ⟨by linarith, h2.le⟩
    obtain ⟨n, h3, h4⟩ := ((j4.eventually (gt_mem_nhds (show (0 : I) < ⟨_, m1⟩ from h1))).and
      (j5.eventually (lt_mem_nhds (show (⟨_, m2⟩ : I) < 1 from h2)))).exists
    have l12 : (⟨_, m1⟩ : I) < ⟨_, m2⟩ := by show (2*a+b)/3 < (a+2*b)/3; linarith
    obtain ⟨t₁, -, e₁⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) (j2 n).continuousOn ⟨h3.le, (l12.trans h4).le⟩
    obtain ⟨t₂, -, e₂⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) (j2 n).continuousOn ⟨(h3.trans l12).le, h4.le⟩
    have l3 : t₁ < t₂ := (j1 n).lt_iff_lt.1 (by rw [e₁, e₂]; exact l12)
    obtain ⟨t, ht, h5⟩ := nc_chart (h.sparse n) (h.ext n) t₁ t₁.2 t₂ t₂.2 l3
    have mt : t ∈ I := ⟨t₁.2.1.trans ht.1, ht.2.trans t₂.2.2⟩
    have h6 : F (J n ⟨t, mt⟩) = φ n ((B n).run t) := by rw [eF, hg]
    have h7 : F (J n t₁) = φ n ((B n).run t₁) := by rw [eF, hg]
    have r1 : ((J n t₁ : I) : ℝ) = (2*a+b)/3 := by rw [e₁]
    have r2 : ((J n t₂ : I) : ℝ) = (a+2*b)/3 := by rw [e₂]
    have r3 : ((J n t₁ : I) : ℝ) ≤ J n ⟨t, mt⟩ := (j1 n).monotone (show t₁ ≤ ⟨t, mt⟩ from ht.1)
    have r4 : ((J n ⟨t, mt⟩ : I) : ℝ) ≤ J n t₂ := (j1 n).monotone (show ⟨t, mt⟩ ≤ t₂ from ht.2)
    by_contra hn
    push Not at hn
    refine h5 ?_
    show φ n ((B n).run t) = φ n ((B n).run t₁)
    rw [← h6, ← h7]
    exact (hn _ ⟨by linarith, by linarith⟩).trans (hn _ ⟨by linarith, by linarith⟩).symm
  obtain ⟨e, he⟩ := run_iso cF.continuousOn nF
  have he' : ∀ s : I, (Curve.ofFun F).run (e s) = g s := fun s => (he s).trans (eF s)
  have z0 : e 0 = 0 := e.map_bot
  have z1 : e 1 = 1 := e.map_top
  have q0 : (Curve.ofFun F).run 0 = pt 0 := by have := he' 0; rw [z0, e0] at this; exact this
  have q1 : (Curve.ofFun F).run 1 = pt 0 := by have := he' 1; rw [z1, e1] at this; exact this
  refine ⟨Curve.ofFun F, fun n t => e (J n t), fun n => e.strictMono.comp (j1 n), fun n => e.continuous.comp (j2 n),
    fun n t => (he' _).trans (hg n t), fun n s hs => ?_, q0, q1, fun s h0 h1 => ?_⟩
  · have hs' : g (e.symm s) ∈ U n := by rw [← he', OrderIso.apply_symm_apply]; exact hs
    have hne : pt 0 ∉ U n := fun h' => by
      obtain ⟨w, hw, e'⟩ := h.sub n h'
      exact ne_zero_H hw (pt_inj e')
    obtain ⟨m, t, hm⟩ := cover (e.symm s) (fun h' => hne (by rw [h', e0] at hs'; exact hs')) (fun h' => hne (by rw [h', e1] at hs'; exact hs'))
    obtain ⟨t', h1, h2⟩ := lift_le j3 eγ (le_max_right n m) t
    have h3 : γ (max n m) t' ∈ U n := by rw [h2, ← hg, hm]; exact hs'
    obtain ⟨r, h4, -⟩ := out n _ (le_max_left n m) t' h3
    exact ⟨r, by rw [h4, h1, hm, OrderIso.apply_symm_apply]⟩
  · obtain ⟨n, t, hn⟩ := cover (e.symm s) (fun h' => h0 (by rw [← e.apply_symm_apply s, h', z0]))
      (fun h' => h1 (by rw [← e.apply_symm_apply s, h', z1]))
    exact ⟨n, t, by rw [hn, OrderIso.apply_symm_apply]⟩

/-! ### The clauses -/

section Clauses

variable (h : Nest φ ψ U V B) (P : Par φ U B G J)
include h P

theorem Par.inner {n : ℕ} {t : I} (ht : G.run (J n t) ∈ U n) : (B n).run t ∈ half :=
  half_of_img (h.ext n) (h.sub n) (h.run_mem n t) (by rw [← P.run]; exact ht)

/-- A point which a block visits once is visited once. -/
theorem Par.times {n : ℕ} {z : ℂ} (hz : z ∈ H) {t : I} (ht : (B n).times (pt z) = {(t : ℝ)}) :
    G.times (φ n (pt z)) = {((J n t : I) : ℝ)} := by
  have hzU : φ n (pt z) ∈ U n := (h.ext n).1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨(J n t).2, by rw [P.run, (run_of_times ht).2]⟩, fun s hs => ?_⟩
  obtain ⟨r, hr⟩ := P.mem n ⟨s, hs.1⟩ (by rw [hs.2]; exact hzU)
  have h1 : G.run (J n r) = φ n (pt z) := by rw [hr]; exact hs.2
  have h2 := P.inner h (by rw [h1]; exact hzU)
  have h3 : (B n).run r = pt z := (h.ext n).1.2.2.1.injOn h2 ⟨z, hz, rfl⟩ (by rw [← P.run]; exact h1)
  have h4 : (r : ℝ) ∈ (B n).times (pt z) := ⟨r.2, h3⟩
  rw [ht, mem_singleton_iff] at h4
  rw [← Subtype.ext h4, hr]

theorem Par.region (n : ℕ) : closure (G.inRegion (U n)) = Icc ((J n 0 : I) : ℝ) (J n 1) := by
  refine Subset.antisymm (closure_minimal (fun s hs => ?_) isClosed_Icc) fun s hs => ?_
  · obtain ⟨t, ht⟩ := P.mem n ⟨s, hs.1⟩ hs.2
    have e : s = ((J n t : I) : ℝ) := by rw [ht]
    rw [e]; exact ⟨(P.mono n).monotone t.2.1, (P.mono n).monotone t.2.2⟩
  · have sI : s ∈ I := ⟨(J n 0).2.1.trans hs.1, hs.2.trans (J n 1).2.2⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (zero_le_one : (0 : I) ≤ 1) (P.cts n).continuousOn
      (show (⟨s, sI⟩ : I) ∈ Icc (J n 0) (J n 1) from ⟨hs.1, hs.2⟩)
    have e : s = ((J n t : I) : ℝ) := by rw [ht]
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 (P.cts n) t ε hε
    obtain ⟨r, ⟨v, hv, hr⟩, h2⟩ := Metric.mem_closure_iff.1 ((h.sparse n).2 t.2) δ hδ
    obtain ⟨hrI, hr'⟩ := run_of_times hr
    refine ⟨J n ⟨r, hrI⟩, ⟨(J n _).2, ?_⟩, ?_⟩
    · rw [P.run]; show φ n ((B n).run r) ∈ _; rw [hr']; exact (h.ext n).1.2.2.1.mapsTo ⟨v, hv, rfl⟩
    · have h3 := h1 ⟨r, hrI⟩ (by rw [Subtype.dist_eq, dist_comm]; exact h2)
      rw [e, dist_comm]; exact h3

theorem Par.nonempty (n : ℕ) : (G.inRegion (U n)).Nonempty := by
  rw [← closure_nonempty_iff, P.region h n]
  exact nonempty_Icc.2 ((P.mono n).monotone (show (0 : I) ≤ 1 from zero_le_one))

theorem Par.first (n : ℕ) : G.firstIn (U n) = J n 0 := by
  have h1 : IsGLB (closure (G.inRegion (U n))) ((J n 0 : I) : ℝ) := by
    rw [P.region h n]; exact isGLB_Icc ((P.mono n).monotone (show (0 : I) ≤ 1 from zero_le_one))
  exact ((isGLB_iff_of_subset_of_subset_closure subset_closure Subset.rfl).2 h1).csInf_eq (P.nonempty h n)

theorem Par.last (n : ℕ) : G.lastIn (U n) = J n 1 := by
  have h1 : IsLUB (closure (G.inRegion (U n))) ((J n 1 : I) : ℝ) := by
    rw [P.region h n]; exact isLUB_Icc ((P.mono n).monotone (show (0 : I) ≤ 1 from zero_le_one))
  exact ((isLUB_iff_of_subset_of_subset_closure subset_closure Subset.rfl).2 h1).csSup_eq (P.nonempty h n)

theorem Par.block (n : ℕ) : G.inBlock (U n) = (B n).map (φ n) := by
  unfold Curve.inBlock
  rw [P.first h, P.last h]
  have hd : (0 : ℝ) < J n 1 - J n 0 := sub_pos.2 (P.mono n (show (0 : I) < 1 from zero_lt_one))
  have cp : Continuous fun t : I => φ n ((B n).run t) :=
    (cont_chart (h.trace n) (h.ext n)).comp_continuous continuous_subtype_val fun t => t.2
  have hcr := cont G
  let p : RawCurve := ⟨fun t => φ n ((B n).run t), cp⟩
  let r : RawCurve := ⟨fun s => G.run (J n 0 + (J n 1 - J n 0) * s), by fun_prop⟩
  have e1 : (B n).map (φ n) = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw (q := p) fun u => rfl
  have e2 : G.part (J n 0) (J n 1) = Curve.ofRaw r := N1_2.ofFun_eq_ofRaw (q := r) fun u => rfl
  rw [e1, e2]
  have hm : ∀ u : I, (((J n u : I) : ℝ) - J n 0) / (J n 1 - J n 0) ∈ I := fun u =>
    by
    have a1 : ((J n 0 : I) : ℝ) ≤ J n u := (P.mono n).monotone (show 0 ≤ u from u.2.1)
    have a2 : ((J n u : I) : ℝ) ≤ J n 1 := (P.mono n).monotone (show u ≤ 1 from u.2.2)
    exact ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  symm
  refine N6_3.ofRaw_comp_mono (ψ := fun u => ⟨_, hm u⟩) ?_ (fun u v huv => ?_) ?_ ?_ fun u => ?_
  · have := P.cts n
    exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.coe_le_coe.1 (div_le_div_of_nonneg_right (sub_le_sub_right (Subtype.coe_le_coe.2 ((P.mono n).monotone huv)) _) hd.le)
  · exact Subtype.ext (by show _ / _ = (0 : ℝ); rw [sub_self, zero_div])
  · exact Subtype.ext (by show _ / _ = (1 : ℝ); exact div_self hd.ne')
  · show φ n ((B n).run u) = G.run (J n 0 + (J n 1 - J n 0) * ((((J n u : I) : ℝ) - J n 0) / (J n 1 - J n 0)))
    rw [mul_div_cancel₀ _ hd.ne', add_sub_cancel, P.run]

theorem Par.single (n : ℕ) : G.singleBlock (U n) := by
  refine ⟨P.nonempty h n, by rw [P.region h, P.first h, P.last h], ?_⟩
  rw [P.block h, N19_2.trace_map_eq (h.trace n).subset (h.ext n).2, h.trace n,
    ← N36_2Fin.Phy.closure_map (h.ext n).2 Subset.rfl, (h.ext n).1.2.2.1.image_eq]

omit P in
theorem Nest.exhaust {v : ℂ} (hv : v ∈ H) : ∃ n, pt v ∈ U n := by
  have h0 : pt v ≠ pt 0 := fun e => ne_zero_H hv (pt_inj e)
  obtain ⟨n, hn⟩ := (h.small {pt v}ᶜ (isOpen_compl_singleton.mem_nhds h0.symm)).exists
  by_contra h'
  exact hn ⟨⟨v, hv, rfl⟩, fun h1 => h' ⟨n, h1⟩⟩ rfl

theorem Par.trace_eq : G.trace = closure half := by
  have hc : IsClosed G.trace := (isCompact_Icc.image (cont G)).isClosed
  refine Subset.antisymm ?_ (closure_minimal ?_ hc)
  · have h0 : pt 0 ∈ closure half := by
      have h1 := (h.shape 0).1
      rw [← h1]; exact h.run_mem 0 0
    rintro _ ⟨s, hs, rfl⟩
    by_cases s0 : (⟨s, hs⟩ : I) = 0
    · rw [show s = 0 from congrArg Subtype.val s0, P.zero]; exact h0
    by_cases s1 : (⟨s, hs⟩ : I) = 1
    · rw [show s = 1 from congrArg Subtype.val s1, P.one]; exact h0
    obtain ⟨n, t, ht⟩ := P.cover _ s0 s1
    have e : s = ((J n t : I) : ℝ) := by rw [ht]
    rw [e, P.run]
    refine closure_mono (h.sub n) ?_
    rw [← (h.ext n).1.2.2.1.image_eq, N36_2Fin.Phy.closure_map (h.ext n).2 Subset.rfl]
    exact ⟨_, h.run_mem n t, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨n, hn⟩ := h.exhaust hv
    have h1 := (P.single h n).2.2 ▸ subset_closure hn
    rw [Curve.inBlock, P.first h, P.last h, N15_1.trace_part G (J n 0).2.1 ((P.mono n).monotone (show (0 : I) ≤ 1 from zero_le_one)) (J n 1).2.2] at h1
    obtain ⟨s, hs, e⟩ := h1
    exact ⟨s, ⟨(J n 0).2.1.trans hs.1, hs.2.trans (J n 1).2.2⟩, e⟩

theorem Par.sparse : N36_2Fin.Sparse G := by
  constructor
  · have h1 : ∀ n, ∀ᵐ v ∂HA, v ∈ localCoord (φ n) '' H → Once G v := fun n => by
      refine ae_fwd1 (crd_of (h.ext n) (h.sub n)) ?_
      filter_upwards [(h.sparse n).1, ae_restrict_mem openH.measurableSet] with z h2 hz
      have h3 := N36_2Fin.times_of_once h2
      have h4 : (B n).firstTime {pt z} ∈ (B n).times (pt z) := by rw [h3]; rfl
      have h5 := P.times h hz (t := ⟨_, h4.1⟩) h3
      rw [(crd_eq (h.ext n) (h.sub n) hz).1] at h5
      exact once_of_times h5
    filter_upwards [ae_all_iff.2 h1, ae_restrict_mem openH.measurableSet] with v h2 hv
    obtain ⟨n, hn⟩ := h.exhaust hv
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := (h.ext n).1.2.2.1.surjOn hn
    rw [(crd_eq (h.ext n) (h.sub n) hz).1] at e
    exact h2 n ⟨z, hz, pt_inj e⟩
  · have h1 : Ioo (0 : ℝ) 1 ⊆ closure {t | ∃ v ∈ H, G.times (pt v) = {t}} := fun s hs => by
      have sI : s ∈ I := ⟨hs.1.le, hs.2.le⟩
      obtain ⟨n, t, ht⟩ := P.cover ⟨s, sI⟩ (fun e => hs.1.ne' (congrArg Subtype.val e)) fun e => hs.2.ne (congrArg Subtype.val e)
      have e : s = ((J n t : I) : ℝ) := by rw [ht]
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨δ, hδ, h1⟩ := Metric.continuous_iff.1 (P.cts n) t ε hε
      obtain ⟨r, ⟨v, hv, hr⟩, h2⟩ := Metric.mem_closure_iff.1 ((h.sparse n).2 t.2) δ hδ
      have hrI := (run_of_times hr).1
      have h5 := P.times h hv (t := ⟨r, hrI⟩) hr
      rw [(crd_eq (h.ext n) (h.sub n) hv).1] at h5
      refine ⟨_, ⟨_, (crd_eq (h.ext n) (h.sub n) hv).2, h5⟩, ?_⟩
      have h3 := h1 ⟨r, hrI⟩ (by rw [Subtype.dist_eq, dist_comm]; exact h2)
      rw [e, dist_comm]; exact h3
    have h2 := closure_minimal h1 isClosed_closure
    rwa [closure_Ioo (zero_ne_one (α := ℝ))] at h2

end Clauses

/-- **The step.** -/
theorem unionStep : UnionStep := fun φ ψ U V B h => by
  obtain ⟨G, J, P⟩ := exists_par h
  exact ⟨G, ⟨P.zero, P.one, P.trace_eq h, P.sparse h⟩, fun n => ⟨P.single h n, P.block h n⟩⟩

end IGBlueprint.Lib.N49_2Fin
