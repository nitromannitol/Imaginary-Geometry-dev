import IGBlueprint.Lib.N50_2FinZMks
import IGBlueprint.Lib.N50_2FinYFld

/-!
# Node 50.2, step `LowStep`: the chart of a disk, read from the contour

`Cel η V F`: the map `F` is a conformal map of the half-plane onto `V`, and the path `η` starts its visits of `V` at `F 0` and ends them at `F ∞`.
`Cel.same`: such a map is unique up to a dilation. `Cel.sim`: a similarity of the plane. `cel_right`, `cel_left`: the charts of the lenses of a mark.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace IGBlueprint.Lib.N50_2Fin.LowY

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N36_2Fin (Lnk fw usr crd)
open Function (invFunOn)

local notation "I" => unitInterval

/-- The times in `V`. -/
def tms (η : ℝ → ℂ) (V : Set ℂ) : Set ℝ := {t | η t ∈ V}

/-- **The chart of a disk of the contour.** -/
structure Cel (η : ℝ → ℂ) (V : Set ℂ) (F : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ F H
  bij : BijOn F H V
  bb : BddBelow (tms η V)
  ba : BddAbove (tms η V)
  bot : (𝓝[tms η V] sInf (tms η V)).NeBot
  top : (𝓝[tms η V] sSup (tms η V)).NeBot
  lo : Tendsto (fun t => invFunOn F H (η t)) (𝓝[tms η V] sInf (tms η V)) (𝓝 0)
  hi : Tendsto (fun t => ‖invFunOn F H (η t)‖) (𝓝[tms η V] sSup (tms η V)) atTop

variable {η η' : ℝ → ℂ} {V : Set ℂ} {F G : ℂ → ℂ}

/-- **The chart is unique up to a dilation.** -/
theorem Cel.same (h : Cel η V F) (h' : Cel η V G) : ∃ s : ℝ, 0 < s ∧ ∀ z ∈ H, F z = G (s * z) := by
  obtain ⟨a, b, c, d, hdet, hM⟩ := N29_8Plane.exists_mob h.diff h.bij h'.diff h'.bij
  have mem : ∀ {K : ℂ → ℂ}, Cel η V K → ∀ t ∈ tms η V, invFunOn K H (η t) ∈ H ∧ K (invFunOn K H (η t)) = η t := fun {K} k t ht =>
    ⟨Function.invFunOn_mem (k.bij.surjOn ht), Function.invFunOn_eq (k.bij.surjOn ht)⟩
  have key : ∀ t ∈ tms η V, QuantumZipper.CA.realMobius a b c d (invFunOn F H (η t)) = invFunOn G H (η t) := fun t ht => by
    obtain ⟨m1, m2⟩ := mem h t ht
    obtain ⟨n1, n2⟩ := mem h' t ht
    obtain ⟨p1, p2⟩ := hM _ m1
    exact h'.bij.injOn p1 n1 (by rw [← p2, m2, n2])
  have ev : ∀ u, ∀ᶠ t in 𝓝[tms η V] u, t ∈ tms η V := fun u => eventually_mem_nhdsWithin
  have := h.bot
  have := h.top
  obtain ⟨s, hs, hsM⟩ := N29_8Plane.mob_dil hdet (F := 𝓝[tms η V] sInf (tms η V)) (F' := 𝓝[tms η V] sSup (tms η V))
    (z := fun t => invFunOn F H (η t)) ((ev _).mono fun t ht => (mem h t ht).1) h.lo (h'.lo.congr' ((ev _).mono fun t ht => (key t ht).symm))
    ((ev _).mono fun t ht => (mem h t ht).1) h.hi (h'.hi.congr' ((ev _).mono fun t ht => congrArg norm (key t ht).symm))
  exact ⟨s, hs, fun z hz => by rw [(hM z hz).2, hsM z hz]⟩

/-- **A similarity of the plane** with a change of time. -/
theorem Cel.sim {a b : ℂ} (ha : a ≠ 0) {κ τ : ℝ} (hκ : 0 < κ) (e : ∀ t, a * η' t + b = η (κ * t + τ)) {V' : Set ℂ} (h : Cel η' V' F) :
    Cel η ((fun z => a * z + b) '' V') fun z => a * F z + b := by
  have inj : Function.Injective fun z : ℂ => a * z + b := fun x y hxy => mul_left_cancel₀ ha (add_right_cancel hxy)
  let φ : ℝ ≃o ℝ := (OrderIso.mulLeft₀ κ hκ).trans (OrderIso.addRight τ)
  have hφ : ∀ t, φ t = κ * t + τ := fun t => rfl
  have hφc : Continuous φ := φ.continuous
  have hQ : tms η ((fun z => a * z + b) '' V') = φ '' tms η' V' := by
    ext t
    constructor
    · rintro ⟨x, hx, hxe⟩
      refine ⟨φ.symm t, ?_, φ.apply_symm_apply t⟩
      have h1 : a * η' (φ.symm t) + b = η t := by rw [e, ← hφ, φ.apply_symm_apply]
      have h2 : η' (φ.symm t) = x := inj (h1.trans hxe.symm)
      show η' _ ∈ V'
      rw [h2]; exact hx
    · rintro ⟨r, hr, rfl⟩
      exact ⟨η' r, hr, by rw [hφ]; exact e r⟩
  have hne : (tms η' V').Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    have := h.bot
    rw [hn, nhdsWithin_empty] at this
    exact this.ne rfl
  have hinv : ∀ r ∈ tms η' V', invFunOn (fun z => a * F z + b) H (η (φ r)) = invFunOn F H (η' r) := fun r hr => by
    obtain ⟨y, hy, hye⟩ := h.bij.surjOn hr
    have h1 : a * F y + b = η (φ r) := by rw [hye, hφ]; exact e r
    have ij : InjOn (fun z => a * F z + b) H := fun u hu v hv huv => h.bij.injOn hu hv (inj huv)
    have e1 : invFunOn (fun z => a * F z + b) H (a * F y + b) = y := ij.leftInvOn_invFunOn hy
    have e2 : invFunOn F H (F y) = y := h.bij.injOn.leftInvOn_invFunOn hy
    rw [← h1, ← hye, e1, e2]
  have hmap : ∀ s, 𝓝[φ '' tms η' V'] (φ s) = Filter.map φ (𝓝[tms η' V'] s) := fun s =>
    (φ.toHomeomorph.isEmbedding.map_nhdsWithin_eq _ _).symm
  have i1 : sInf (φ '' tms η' V') = φ (sInf (tms η' V')) := (φ.map_csInf' hne h.bb).symm
  have i2 : sSup (φ '' tms η' V') = φ (sSup (tms η' V')) := (φ.map_csSup' hne h.ba).symm
  have n1 := h.bot
  have n2 := h.top
  refine ⟨(h.diff.const_mul a).add_const b, ⟨fun z hz => ⟨F z, h.bij.mapsTo hz, rfl⟩, fun u hu v hv huv => h.bij.injOn hu hv (inj huv), ?_⟩,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, rfl⟩ := h.bij.surjOn hx
    exact ⟨y, hy, rfl⟩
  · rw [hQ]; exact φ.monotone.map_bddBelow h.bb
  · rw [hQ]; exact φ.monotone.map_bddAbove h.ba
  · rw [hQ, i1, hmap]; exact n1.map _
  · rw [hQ, i2, hmap]; exact n2.map _
  · rw [hQ, i1, hmap, tendsto_map'_iff]
    exact h.lo.congr' (eventually_mem_nhdsWithin.mono fun r hr => (hinv r hr).symm)
  · rw [hQ, i2, hmap, tendsto_map'_iff]
    exact h.hi.congr' (eventually_mem_nhdsWithin.mono fun r hr => congrArg norm (hinv r hr).symm)

/-- The clock of the future of a point, on all times. -/
def thc (T t : ℝ) : I := ⟨usr (max (t - T) 0), (N36_2Fin.usr_mem (le_max_right _ _)).1⟩

theorem thc_of {T t : ℝ} (h : T ≤ t) : (thc T t : ℝ) = usr (t - T) := by
  show usr (max (t - T) 0) = _
  rw [max_eq_left (by linarith)]

theorem thc_cont (T : ℝ) : Continuous (thc T) := by
  refine Continuous.subtype_mk ?_ _
  unfold usr
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  have : 0 ≤ max (t - T) 0 := le_max_right _ _
  linarith

theorem thc_mono (T : ℝ) : Monotone (thc T) := fun s t h => by
  show usr _ ≤ usr _
  have h0 : 0 ≤ max (s - T) 0 := le_max_right _ _
  have h1 : max (s - T) 0 ≤ max (t - T) 0 := max_le_max (by linarith) le_rfl
  unfold usr
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- **The chart of a disk which is linked with the contour.** -/
theorem cel_of_lnk {A : Curve} {f : SphereMap} {c : Contour} {z : ℂ} {g : I → I} (N : Lnk A f (fw c z) (pt '' V) g) (hc : c.proper)
    (hVb : Bornology.IsBounded V) (hV : ∀ t, c.η t ∈ V → c.through z ≤ t) (hF : DifferentiableOn ℂ F H) (hf : ∀ x ∈ H, f (pt x) = pt (F x)) :
    Cel c.η V F := by
  set T := c.through z with hT
  set Q := tms c.η V with hQd
  have hij : BijOn F H V := by
    refine ⟨fun x hx => ?_, fun x hx y hy hxy => ?_, fun v hv => ?_⟩
    · obtain ⟨w, hw, e⟩ := N.bij.mapsTo ⟨x, hx, rfl⟩
      rw [hf x hx] at e
      exact OnePoint.coe_injective e ▸ hw
    · exact OnePoint.coe_injective (N.bij.injOn ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩ ((hf x hx).trans ((congrArg pt hxy).trans (hf y hy).symm)))
    · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := N.bij.surjOn ⟨v, hv, rfl⟩
      exact ⟨x, hx, OnePoint.coe_injective ((hf x hx).symm.trans e)⟩
  obtain ⟨M, hM⟩ := LastZ.bdd_visits hc hVb
  have bb : BddBelow Q := ⟨-M, fun t ht => (abs_le.1 (hM t ht)).1⟩
  have ba : BddAbove Q := ⟨M, fun t ht => (abs_le.1 (hM t ht)).2⟩
  have hfw : ∀ t, T ≤ t → fw c z (thc T t) = pt (c.η t) := fun t ht => by rw [thc_of ht]; exact N36_2Fin.fw_usr ht
  set U : Set I := {u : I | fw c z u ∈ pt '' V} with hU
  have hQU : thc T '' Q = U := by
    ext u
    constructor
    · rintro ⟨t, ht, rfl⟩
      show fw c z (thc T t) ∈ pt '' V
      rw [hfw t (hV t ht)]; exact ⟨_, ht, rfl⟩
    · rintro ⟨v, hv, e⟩
      obtain ⟨h1, h2⟩ := N36_2Fin.fw_pt e.symm
      have h0 : 0 ≤ (u : ℝ) / (1 - u) := div_nonneg u.2.1 (by linarith)
      refine ⟨T + u / (1 - u), by show c.η _ ∈ V; rw [h2]; exact hv, Subtype.ext ?_⟩
      rw [thc_of (by linarith), add_sub_cancel_left]
      exact N36_2Fin.inv_usr h1
  have hUne : U.Nonempty := by
    have h1 := N.ends 0
    exact closure_nonempty_iff.1 ⟨_, h1⟩
  have hne : Q.Nonempty := by rw [← hQU] at hUne; exact hUne.of_image
  have mI := csInf_mem_closure hne bb
  have mS := csSup_mem_closure hne ba
  have cl : ∀ t ∈ closure Q, thc T t ∈ closure U := fun t ht => by
    rw [← hQU]; exact image_closure_subset_closure_image (thc_cont T) ⟨t, ht, rfl⟩
  have rg : closure U ⊆ range g := closure_minimal (fun u hu => N.ran u hu) (isCompact_range N.cont).isClosed
  have g0 : thc T (sInf Q) = g 0 := by
    refine le_antisymm ?_ ?_
    · have : closure U ⊆ Ici (thc T (sInf Q)) := closure_minimal (by
        rw [← hQU]; rintro _ ⟨t, ht, rfl⟩; exact thc_mono T (csInf_le bb ht)) isClosed_Ici
      exact this (N.ends 0)
    · obtain ⟨s, hs⟩ := rg (cl _ mI)
      rw [← hs]; exact N.mono.monotone s.2.1
  have g1 : thc T (sSup Q) = g 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨s, hs⟩ := rg (cl _ mS)
      rw [← hs]; exact N.mono.monotone s.2.2
    · have : closure U ⊆ Iic (thc T (sSup Q)) := closure_minimal (by
        rw [← hQU]; rintro _ ⟨t, ht, rfl⟩; exact thc_mono T (le_csSup ba ht)) isClosed_Iic
      exact this (N.ends 1)
  have hcrd : ∀ t ∈ Q, invFunOn F H (c.η t) = crd A g (thc T t) ∧ A.run (Function.invFun g (thc T t) : I) = pt (invFunOn F H (c.η t)) := fun t ht => by
    have hm : fw c z (thc T t) ∈ pt '' V := by rw [hfw t (hV t ht)]; exact ⟨_, ht, rfl⟩
    obtain ⟨c1, c2, c3⟩ := N.crd_spec hm
    rw [hf _ c1, hfw t (hV t ht)] at c3
    have e : invFunOn F H (c.η t) = crd A g (thc T t) := by
      rw [← OnePoint.coe_injective c3]; exact hij.injOn.leftInvOn_invFunOn c1
    exact ⟨e, by rw [e, c2]⟩
  have tn : ∀ s : I, ∀ t, thc T t = g s → Tendsto (fun r => pt (invFunOn F H (c.η r))) (𝓝[Q] t) (𝓝 (A.run s)) := fun s t h => by
    have h1 : Tendsto (thc T) (𝓝[Q] t) (𝓝[U] (g s)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨h ▸ (thc_cont T).continuousAt.mono_left nhdsWithin_le_nhds, eventually_mem_nhdsWithin.mono fun r hr => ?_⟩
      rw [← hQU]; exact ⟨r, hr, rfl⟩
    exact ((N.tend s).comp h1).congr' (eventually_mem_nhdsWithin.mono fun r hr => (hcrd r hr).2)
  refine ⟨hF, hij, bb, ba, mem_closure_iff_nhdsWithin_neBot.1 mI, mem_closure_iff_nhdsWithin_neBot.1 mS, ?_, ?_⟩
  · have h1 := tn 0 _ g0
    have h2 : A.run ((0 : I) : ℝ) = pt 0 := N.start
    rw [h2] at h1
    exact (N1_1.continuousAt_value 0).tendsto.comp h1
  · have h1 := tn 1 _ g1
    have h2 : A.run ((1 : I) : ℝ) = pole := N.finish
    rw [h2] at h1
    exact N29_8Plane.far_of_pole h1

/-- The path of a contour, outwards on the side `s`. -/
def owd (η : ℝ → ℂ) (s : Side) : ℝ → ℂ := s.select (fun t => η (-t)) η

variable {k : ℝ} {c : Contour} {z : ℂ} {l : Lens} {d : Walls} {s : Side}

theorem win_bdd (h : IsCompact (closure (points l.dom))) : Bornology.IsBounded (points (l.window z)) := by
  rw [LastZ.win_eq]
  exact ((h.image (f := fun a => Complex.exp a + z) (by fun_prop)).isBounded).subset (image_mono subset_closure)

/-- **The chart of a lens of a mark**, both sides. -/
theorem cel_lens (hA : c.atArea) (hm : ∀ t, c.η t = z ↔ t = c.through z) (D : c.onDisks k d z s) (hs : points (c.openSide z s) = LastZ.sd c (c.through z) s)
    (hl : l.atWalls k d s) : Cel (owd c.η s) (points (l.window z)) fun x => l.project x + z := by
  obtain ⟨h1, h2, h3, h4⟩ := D.2.2 l hl
  have hv : l.valid := hl.1.1
  have hF : DifferentiableOn ℂ (fun x => l.project x + z) H := (N36_2Fin.prj_diff hv).add_const z
  have hsub : points (l.window z) ⊆ LastZ.sd c (c.through z) s := hs ▸ LastZ.comp_sub h3
  cases s
  · rw [N48_4Fin.outward_bwc hm] at h4
    obtain ⟨g, N⟩ := N48_4Fin.link' (N48_4Fin.bwc_area hA) h2.1 h4 (N36_2Fin.fib_countable hv h1 z)
    have h5 := cel_of_lnk N (N48_4Fin.bwc_area hA).1 (win_bdd h1) (fun t ht => ?_) hF fun x hx => N34_5FinPrj.chartAt_pt hv z hx
    · have h6 := h5.sim (η := owd c.η .left) (a := 1) (b := 0) one_ne_zero (κ := 1) (τ := -(2 * c.through z)) one_pos fun t => by
        show 1 * c.η (2 * c.through z - t) + 0 = c.η (-(1 * t + -(2 * c.through z)))
        rw [one_mul, add_zero]; congr 1; ring
      simpa using h6
    · rw [N48_4Fin.bwc_through hm]
      by_contra hn
      exact hsub ht ⟨_, by show c.through z ≤ _; linarith [not_le.1 hn], rfl⟩
  · have e : c.outward z .right = c.side z .right := by
      unfold Contour.outward Side.select
      exact ite_eq_right (by simp)
    rw [e] at h4
    obtain ⟨g, N⟩ := N48_4Fin.link' hA h2.1 h4 (N36_2Fin.fib_countable hv h1 z)
    refine cel_of_lnk N hA.1 (win_bdd h1) (fun t ht => ?_) hF fun x hx => N34_5FinPrj.chartAt_pt hv z hx
    by_contra hn
    exact hsub ht ⟨_, (not_le.1 hn).le, rfl⟩

end IGBlueprint.Lib.N50_2Fin.LowY
