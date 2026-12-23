import IGBlueprint.Lib.N72_4FinUseRst
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N6_5FinShare

/-!
# Node 72.4, `ProbeStep`: clocks

`clk_map`: the clock of the image of a simple curve under an injective map. `Mv`: the clock of a probe `C` along the part of the wall `A` which it follows after
the map `F`. `rg_short`: a shorter first part of an ordinary graph is an ordinary graph.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace IGBlueprint.Lib.N72_4Fin.Prb

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N60_4Fin (run_cont i0 i1)

/-- **The clock of an image.** -/
theorem clk_map {C : Curve} {F : SphereMap} (hC : C.Simple) (hF : Continuous F) (hi : Function.Injective F) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) ∧ N62_7Fin.Clk φ ∧ (∀ s ∈ Icc (0:ℝ) 1, (C.map F).run (φ s) = F (C.run s)) ∧
      ∀ s s', 0 ≤ s → s ≤ s' → s' ≤ 1 → (C.map F).part (φ s) (φ s') = (C.part s s').map F := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := F ∘ C.run) (hF.comp (run_cont C)).continuousOn
  refine ⟨φ, hφ.strict fun a b h0 hab h1 => ⟨b, ⟨hab.le, le_rfl⟩, fun e => hab.ne' (hC ⟨h0.trans hab.le, h1⟩ ⟨h0, hab.le.trans h1⟩ (hi e))⟩,
    hφ.toClk, hφ.run, fun s s' h0 hs h1 => ?_⟩
  have hm : Icc s s' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
  rw [N60_4Fin.part_map h0 hs h1 hF.continuousOn]
  exact N47_2Fin.part_of (d := C.map F) (G := F ∘ C.run) hs (hφ.toClk.cont.mono hm) (hφ.mono.mono hm) fun t ht => hφ.run t (hm ht)

theorem map_simple {C : Curve} {F : SphereMap} (hC : C.Simple) (hF : Continuous F) (hi : Function.Injective F) : (C.map F).Simple := by
  obtain ⟨φ, -, h2, h3, -⟩ := clk_map hC hF hi
  intro a ha b hb e
  obtain ⟨s, hs, rfl⟩ := h2.surj ha
  obtain ⟨r, hr, rfl⟩ := h2.surj hb
  rw [h3 s hs, h3 r hr] at e
  rw [hC hs hr (hi e)]

/-- **The clock `θ` of the probe `C` along the wall `A`**: from the time `v` until `b` the wall is the image of `C` from `c` until `c'`. -/
structure Mv (A C : Curve) (F : SphereMap) (v b c c' : ℝ) (θ : ℝ → ℝ) : Prop where
  pos : 0 < c
  lt : c' < 1
  mono : StrictMonoOn θ (Icc v b)
  left : θ v = c
  right : θ b = c'
  surj : SurjOn θ (Icc v b) (Icc c c')
  run : ∀ r ∈ Icc v b, F (C.run (θ r)) = A.run r
  part : ∀ r ∈ Icc v b, ∀ r' ∈ Icc v b, r < r' → (C.part (θ r) (θ r')).map F = A.part r r'

theorem Mv.mem {A C : Curve} {F : SphereMap} {v b c c' : ℝ} {θ : ℝ → ℝ} (h : Mv A C F v b c c' θ) {r : ℝ} (hr : r ∈ Icc v b) : θ r ∈ Icc c c' :=
  ⟨h.left ▸ h.mono.monotoneOn ⟨le_rfl, hr.1.trans hr.2⟩ hr hr.1, h.right ▸ h.mono.monotoneOn hr ⟨hr.1.trans hr.2, le_rfl⟩ hr.2⟩

theorem Mv.cont {A C : Curve} {F : SphereMap} {v b c c' : ℝ} {θ : ℝ → ℝ} (h : Mv A C F v b c c' θ) (hvb : v ≤ b) : ContinuousOn θ (Icc v b) := by
  have h1 : θ '' Icc v b = Icc c c' := subset_antisymm (by rintro _ ⟨r, hr, rfl⟩; exact h.mem hr) h.surj
  intro r hr
  rcases hvb.eq_or_lt with e | hlt
  · subst e
    rw [Icc_self] at hr ⊢
    obtain rfl := hr
    exact continuousOn_singleton _ _ _ rfl
  have : ContinuousOn (fun x : Icc v b => θ x) univ := by
    refine Continuous.continuousOn ?_
    have hm : Monotone (fun x : Icc v b => (⟨θ x, h.mem x.2⟩ : Icc c c')) := fun x y hxy => h.mono.monotoneOn x.2 y.2 hxy
    have hs : Function.Surjective (fun x : Icc v b => (⟨θ x, h.mem x.2⟩ : Icc c c')) := fun y => by
      obtain ⟨x, hx, e⟩ := h.surj y.2
      exact ⟨⟨x, hx⟩, Subtype.ext e⟩
    exact continuous_subtype_val.comp (hm.continuous_of_surjective hs)
  exact continuousOn_iff_continuous_domRestrict.2 (continuousOn_univ.1 this) r hr

/-- **The clock of a probe which joins the wall.** -/
theorem exists_mv {A C : Curve} {F : SphereMap} (hA : A.Simple) (hC : C.Simple) (hF : Continuous F) (hi : Function.Injective F) {σ σ' v b : ℝ}
    (hσ : 0 < σ) (hσσ : σ < σ') (hσ' : σ' < 1) (hv : 0 ≤ v) (hvb : v < b) (hb : b ≤ 1) (h : (C.map F).part σ σ' = A.part v b) :
    ∃ c c' θ, Mv A C F v b c c' θ ∧ c < c' ∧ (C.part 0 c).map F = (C.map F).part 0 σ ∧ (C.part 0 c').map F = (C.map F).part 0 σ' := by
  obtain ⟨φ, h1, h2, h3, h4⟩ := clk_map hC hF hi
  have hD := map_simple hC hF hi
  obtain ⟨θ, hθ⟩ := N6_5Fin.share hA hD hv hvb hb hσ.le hσσ hσ'.le h.symm
  have mD : ∀ r ∈ Icc v b, θ r ∈ Icc (0 : ℝ) 1 := fun r hr => ⟨hσ.le.trans (hθ.mem r hr).1, (hθ.mem r hr).2.trans hσ'.le⟩
  have hex : ∀ r : ℝ, ∃ s, r ∈ Icc v b → s ∈ Icc (0:ℝ) 1 ∧ φ s = θ r := fun r => by
    by_cases hr : r ∈ Icc v b
    · obtain ⟨s, hs, e⟩ := h2.surj (mD r hr)
      exact ⟨s, fun _ => ⟨hs, e⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose χ hχ using hex
  have mv : v ∈ Icc v b := ⟨le_rfl, hvb.le⟩
  have mb : b ∈ Icc v b := ⟨hvb.le, le_rfl⟩
  have hm : StrictMonoOn χ (Icc v b) := fun r hr r' hr' hrr => by
    have := hθ.mono hr hr' hrr
    rw [← (hχ r hr).2, ← (hχ r' hr').2] at this
    exact (h1.lt_iff_lt (hχ r hr).1 (hχ r' hr').1).1 this
  refine ⟨χ v, χ b, χ, ⟨?_, ?_, hm, rfl, rfl, ?_, ?_, ?_⟩, hm mv mb hvb, ?_, ?_⟩
  · refine lt_of_le_of_ne (hχ v mv).1.1 fun e => ?_
    have := (hχ v mv).2
    rw [← e, h2.zero, hθ.left] at this
    exact hσ.ne this
  · refine lt_of_le_of_ne (hχ b mb).1.2 fun e => ?_
    have := (hχ b mb).2
    rw [e, h2.one, hθ.right] at this
    exact hσ'.ne' this
  · intro s hs
    have hsI : s ∈ Icc (0:ℝ) 1 := ⟨(hχ v mv).1.1.trans hs.1, hs.2.trans (hχ b mb).1.2⟩
    obtain ⟨r, hr, e⟩ := hθ.surj (φ s) ⟨by
      rw [← hθ.left, ← (hχ v mv).2]; exact h2.mono (hχ v mv).1 hsI hs.1, by
      rw [← hθ.right, ← (hχ b mb).2]; exact h2.mono hsI (hχ b mb).1 hs.2⟩
    exact ⟨r, hr, h1.injOn (hχ r hr).1 hsI ((hχ r hr).2.trans e)⟩
  · intro r hr
    rw [← h3 _ (hχ r hr).1, (hχ r hr).2]
    exact hθ.run r hr
  · intro r hr r' hr' hrr
    rw [← h4 _ _ (hχ r hr).1.1 (hm hr hr' hrr).le (hχ r' hr').1.2, (hχ r hr).2, (hχ r' hr').2]
    exact (hθ.part hA hD hv hb hσ.le hσ'.le hr hr' hrr).symm
  · rw [← h4 0 _ le_rfl (hχ v mv).1.1 (hχ v mv).1.2, h2.zero, (hχ v mv).2, hθ.left]
  · rw [← h4 0 _ le_rfl (hχ b mb).1.1 (hχ b mb).1.2, h2.zero, (hχ b mb).2, hθ.right]

/-- **A shorter first part of an ordinary graph is an ordinary graph.** -/
theorem rg_short {k : ℝ} {T : TestFamily} {V : Window} {h : Fld V} {W : Word} {A : Curve} (hA : A.Simple) {b r e : ℝ} (hb : 0 ≤ b) (hbr : b < r) (hre : r ≤ e)
    (he : e ≤ 1) (hR : Rg k T h W (A.part b e) fun _ _ _ _ => True) : Rg k T h W (A.part b r) fun _ _ _ _ => True := by
  obtain ⟨U, f, a, N, C, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, v, hv, h10, h11, -⟩ := hR
  have hbe : b < e := hbr.trans_le hre
  have hd : 0 < e - b := by linarith
  have hsub : (C.part 0 v).trace ⊆ closure half := by
    refine h11.trans (sdiff_subset.trans (closure_mono ?_))
    rintro _ ⟨z, hz, rfl⟩; exact ⟨z, h8 hz, rfl⟩
  have hfc : ContinuousOn f (closure half) := h4.1.2
  have hmv : ∀ s ∈ Icc (0:ℝ) 1, C.run (0 + (v - 0) * s) ∈ closure half := fun s hs => hsub (by
    rw [N60_4Fin.part_tr C le_rfl hv.1.le hv.2.le]
    exact ⟨_, ⟨by nlinarith [hs.1, hv.1], by nlinarith [hs.2, hv.1]⟩, rfl⟩)
  have hG1 : ContinuousOn (fun s => f (C.run (0 + (v - 0) * s))) (Icc 0 1) := hfc.comp ((run_cont C).comp (by fun_prop)).continuousOn hmv
  have e1 : (C.part 0 v).map f = Curve.ofFun fun s => f (C.run (0 + (v - 0) * s)) :=
    N47_2Fin.map_ofFun (F := fun s => C.run (0 + (v - 0) * s)) ((run_cont C).comp (by fun_prop)).continuousOn (hfc.mono (by
      rintro _ ⟨s, hs, rfl⟩; exact hmv s hs))
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hG1
  obtain ⟨ψ, hψ⟩ := N6_5Fin.par_part hA hb hbe he
  have hrun : ∀ t ∈ Icc (0:ℝ) 1, (A.part b e).run (φ t) = f (C.run (0 + (v - 0) * t)) := by rw [h10, e1]; exact hφ.run
  have hs0 : (r - b) / (e - b) ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩
  have hs0' : 0 < (r - b) / (e - b) := div_pos (by linarith) hd
  obtain ⟨s, hs, hse⟩ := hφ.surj (hψ.mem _ hs0)
  have hs1 : 0 < s := lt_of_le_of_ne hs.1 fun h => by
    have := hψ.mono i0 hs0 hs0'
    rw [← hse, ← h, hφ.zero, hψ.zero] at this
    exact lt_irrefl _ this
  have hvs : v * s ∈ Ioo (0:ℝ) 1 := ⟨mul_pos hv.1 hs1, by nlinarith [hv.1, hv.2, hs.2]⟩
  have hvs' : v * s ≤ v := by nlinarith [hv.1, hs.2]
  have hm : Icc 0 s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hs.2
  have hm' : Icc 0 ((r - b) / (e - b)) ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl hs0.2
  have k1 := N47_2Fin.part_of (d := A.part b e) (G := fun s => f (C.run (0 + (v - 0) * s))) hs.1 (hφ.toClk.cont.mono hm) (hφ.mono.mono hm)
    fun t ht => hrun t (hm ht)
  have hψk : N62_7Fin.Clk ψ := ⟨hψ.mono.monotoneOn, hψ.mem, fun u hu => by obtain ⟨t, ht, e⟩ := hψ.surj u hu; exact ⟨t, ht, e⟩⟩
  have k2 := N47_2Fin.part_of (d := A.part b e) (G := fun s => A.run (b + (e - b) * s)) hs0.1 (hψk.cont.mono hm') (hψk.mono.mono hm')
    fun t ht => hψ.run t (hm' ht)
  have htr : (C.part 0 (v * s)).trace ⊆ (C.part 0 v).trace := by
    rw [N60_4Fin.part_tr C le_rfl hvs.1.le hvs.2.le, N60_4Fin.part_tr C le_rfl hv.1.le hv.2.le]
    exact image_mono (Icc_subset_Icc le_rfl hvs')
  refine ⟨U, f, a, N, C, G, h1, h2, h3, h4, h5, h6, h7, h8, h9, v * s, hvs, ?_, htr.trans h11, trivial⟩
  rw [hφ.zero, hse] at k1
  rw [hψ.zero] at k2
  replace k1 := k2.symm.trans k1
  have e2 : (C.part 0 (v * s)).map f = Curve.ofFun fun t => f (C.run (0 + (v * s - 0) * t)) :=
    N47_2Fin.map_ofFun (F := fun t => C.run (0 + (v * s - 0) * t)) ((run_cont C).comp (by fun_prop)).continuousOn (hfc.mono (by
      rintro _ ⟨t, ht, rfl⟩
      refine hsub (htr ?_)
      rw [N60_4Fin.part_tr C le_rfl hvs.1.le hvs.2.le]
      exact ⟨_, ⟨by nlinarith [ht.1, hvs.1], by nlinarith [ht.2, hvs.1]⟩, rfl⟩))
  rw [e2]
  refine Eq.trans ?_ (k1.trans ?_)
  · refine N1_2.ofFun_congr fun t _ => ?_
    show A.run _ = A.run _
    congr 1; field_simp; ring
  · refine N1_2.ofFun_congr fun t _ => ?_
    exact congrArg (fun q => f (C.run q)) (by ring)

end IGBlueprint.Lib.N72_4Fin.Prb
