import MoT.S28K1H

/-!
# Piece 16.C2, proof, part 1: curves with the same projection; one lift and its next sheet

`curve_unique`: a curve in the closed half-plane is known from its image under a map which is injective over the open half-plane and has
countable fibres, if it is dense there. `sec_next`: a lift of the first ray and its next sheet are two walls in the sense of 28.K1, so its
pieces are the lenses of the library. `off_walls`: the second line is off both walls at a dense set of times.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function

namespace MoT.S16C2

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (Below deck_zero_comp mem_range_of_notMem pk lineArc lineArc_mid Icc_cases)
open IGBlueprint.Lib.N29_7Fin (LiftOK Walls mem_clH ofReal_clH half_mem exists_walls)
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin
open IGBlueprint.Lib.N62_7Fin (Clocked)
open MoT.S28K1

/-! ### Curves with the same projection -/

/-- Two paths which agree up to a change of clock at a dense set of times agree, if the first one rests where the clock rests. -/
theorem agree {f F : ℝ → Sph} {θ : ℝ → ℝ} (hθ : N62_7Fin.Clk θ) (hf : ContinuousOn f (Icc 0 1)) (hF : ContinuousOn F (Icc 0 1))
    {G : Set ℝ} (hG : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ s ∈ Ioo x y, s ∈ G) (h : ∀ t ∈ Icc (0:ℝ) 1, θ t ∈ G → f t = F (θ t))
    (hfib : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 → (∀ t ∈ Icc a b, θ t = θ a) → f a = f b) : ∀ t ∈ Icc (0:ℝ) 1, f t = F (θ t) := by
  have hE : IsClosed {t ∈ Icc (0:ℝ) 1 | f t = F (θ t)} :=
    (hf.prodMk (hF.comp hθ.cont hθ.maps)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_diagonal
  have hcl : closure {t ∈ Icc (0:ℝ) 1 | θ t ∈ G} ⊆ {t ∈ Icc (0:ℝ) 1 | f t = F (θ t)} :=
    closure_minimal (fun t ht => ⟨ht.1, h t ht.1 ht.2⟩) hE
  intro t₀ ht₀
  set v := θ t₀ with hv
  have hvI := hθ.maps ht₀
  have hK : IsCompact {t ∈ Icc (0:ℝ) 1 | θ t = v} :=
    isCompact_Icc.of_isClosed_subset (hθ.cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) fun t ht => ht.1
  have hne : {t ∈ Icc (0:ℝ) 1 | θ t = v}.Nonempty := ⟨t₀, ht₀, rfl⟩
  have hconst : ∀ a b, a ∈ {t ∈ Icc (0:ℝ) 1 | θ t = v} → b ∈ {t ∈ Icc (0:ℝ) 1 | θ t = v} → a ≤ b → f a = f b := fun a b ha hb hab =>
    hfib a b ha.1.1 hab hb.1.2 fun t ht => by
      have hI : t ∈ Icc (0:ℝ) 1 := ⟨ha.1.1.trans ht.1, ht.2.trans hb.1.2⟩
      have h1 := hθ.mono ha.1 hI ht.1
      have h2 := hθ.mono hI hb.1 ht.2
      rw [ha.2] at h1 ⊢; rw [hb.2] at h2; exact le_antisymm h2 h1
  rcases hvI.1.eq_or_lt with h0 | h0
  · have hb := hK.sSup_mem hne
    set β := sSup {t ∈ Icc (0:ℝ) 1 | θ t = v} with hβ
    have hlt : ∀ t ∈ Icc (0:ℝ) 1, β < t → v < θ t := fun t ht hbt => by
      refine lt_of_le_of_ne ?_ fun e => ?_
      · have := hθ.mono hb.1 ht hbt.le; rwa [hb.2] at this
      · exact absurd (le_csSup hK.bddAbove ⟨ht, e.symm⟩) (not_le.2 hbt)
    have hβ1 : β < 1 := lt_of_le_of_ne hb.1.2 fun e => by
      have := hb.2; rw [e, hθ.one] at this; exact zero_ne_one (h0.trans this.symm)
    have hm : β ∈ closure {t ∈ Icc (0:ℝ) 1 | θ t ∈ G} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set y := min 1 (β + ε / 2) with hy
      have hy1 : β < y := lt_min hβ1 (by linarith)
      have hyI : y ∈ Icc (0:ℝ) 1 := ⟨hb.1.1.trans hy1.le, min_le_left _ _⟩
      obtain ⟨s, hs, hsG⟩ := hG v (θ y) hvI.1 (hlt y hyI hy1) (hθ.maps hyI).2
      obtain ⟨t, ht, rfl⟩ := hθ.surj ⟨hvI.1.trans hs.1.le, hs.2.le.trans (hθ.maps hyI).2⟩
      have h1 : β < t := by
        by_contra hn
        have := hθ.mono ht hb.1 (not_lt.1 hn); rw [hb.2] at this; exact absurd hs.1 (not_lt.2 this)
      have h2 : t < y := by
        by_contra hn
        exact absurd hs.2 (not_lt.2 (hθ.mono hyI ht (not_lt.1 hn)))
      refine ⟨t, ⟨ht, hsG⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have : y ≤ β + ε / 2 := min_le_right _ _
      constructor <;> linarith
    have h3 := (hcl hm).2
    rw [hb.2] at h3
    rw [hconst t₀ β ⟨ht₀, rfl⟩ hb (le_csSup hK.bddAbove ⟨ht₀, rfl⟩)]; exact h3
  · have hb := hK.sInf_mem hne
    set β := sInf {t ∈ Icc (0:ℝ) 1 | θ t = v} with hβ
    have hlt : ∀ t ∈ Icc (0:ℝ) 1, t < β → θ t < v := fun t ht hbt => by
      refine lt_of_le_of_ne ?_ fun e => ?_
      · have := hθ.mono ht hb.1 hbt.le; rwa [hb.2] at this
      · exact absurd (csInf_le hK.bddBelow ⟨ht, e⟩) (not_le.2 hbt)
    have hβ1 : 0 < β := lt_of_le_of_ne hb.1.1 fun e => by
      have := hb.2; rw [← e, hθ.zero] at this; exact h0.ne this
    have hm : β ∈ closure {t ∈ Icc (0:ℝ) 1 | θ t ∈ G} := by
      refine Metric.mem_closure_iff.2 fun ε hε => ?_
      set y := max 0 (β - ε / 2) with hy
      have hy1 : y < β := max_lt hβ1 (by linarith)
      have hyI : y ∈ Icc (0:ℝ) 1 := ⟨le_max_left _ _, hy1.le.trans hb.1.2⟩
      obtain ⟨s, hs, hsG⟩ := hG (θ y) v (hθ.maps hyI).1 (hlt y hyI hy1) hvI.2
      obtain ⟨t, ht, rfl⟩ := hθ.surj ⟨(hθ.maps hyI).1.trans hs.1.le, hs.2.le.trans hvI.2⟩
      have h1 : t < β := by
        by_contra hn
        have := hθ.mono hb.1 ht (not_lt.1 hn); rw [hb.2] at this; exact absurd hs.2 (not_lt.2 this)
      have h2 : y < t := by
        by_contra hn
        exact absurd hs.1 (not_lt.2 (hθ.mono ht hyI (not_lt.1 hn)))
      refine ⟨t, ⟨ht, hsG⟩, ?_⟩
      rw [Real.dist_eq, abs_lt]
      have : β - ε / 2 ≤ y := le_max_right _ _
      constructor <;> linarith
    have h3 := (hcl hm).2
    rw [hb.2] at h3
    rw [← hconst β t₀ hb ⟨ht₀, rfl⟩ (csInf_le hK.bddBelow ⟨ht₀, rfl⟩)]; exact h3

section
attribute [local instance] CurveBorel.sphMetric

/-- A path in a countable set rests. -/
theorem rest_of_countable {f : ℝ → Sph} {a b : ℝ} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) {S : Set Sph} (hS : S.Countable)
    (h : ∀ t ∈ Icc a b, f t ∈ S) : f a = f b :=
  hS.isTotallyDisconnected _ (image_subset_iff.2 h) (isPreconnected_Icc.image _ hf) (mem_image_of_mem _ (left_mem_Icc.2 hab))
    (mem_image_of_mem _ (right_mem_Icc.2 hab))

end

/-- **A curve is known from its projection.** `F` is a simple path in `K`, dense in the set `S` over which `P` is injective. -/
theorem curve_unique {P : SphereMap} {K S : Set Sph} (hP : ContinuousOn P K) (hfib : ∀ q, {z ∈ K | P z = q}.Countable) (hSK : S ⊆ K)
    (hS : ∀ w ∈ S, ∀ z ∈ K, P z = P w → z = w) {F : ℝ → Sph} (hF : ContinuousOn F (Icc 0 1)) (hi : InjOn F (Icc 0 1))
    (hFK : MapsTo F (Icc 0 1) K) (hd : ∀ x y : ℝ, 0 ≤ x → x < y → y ≤ 1 → ∃ s ∈ Ioo x y, F s ∈ S) {c : Curve} (hc : c.trace ⊆ K)
    (h : c.map P = Curve.ofFun fun u => P (F u)) : c = Curve.ofFun F := by
  have hcr : ∀ t ∈ Icc (0:ℝ) 1, c.run t ∈ K := fun t ht => hc ⟨t, ht, rfl⟩
  have hcc : ContinuousOn c.run (Icc 0 1) := (N59_2Fin.continuous_run c).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun u => P (F u)) (hP.comp hF hFK)
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked (F := fun u => P (c.run u)) (hP.comp hcc hcr)
  have hst : StrictMonoOn φ (Icc 0 1) := hφ.strict fun a b ha hab hb => by
    by_contra hn
    push Not at hn
    obtain ⟨m, hm1, hm2⟩ := exists_between hab
    obtain ⟨s, hs, hsS⟩ := hd a m ha hm1 (hm2.le.trans hb)
    obtain ⟨t, ht, htS⟩ := hd m b (ha.trans hm1.le) hm2 hb
    have es := hn s ⟨hs.1.le, (hs.2.trans hm2).le⟩
    have et := hn t ⟨(hm1.trans ht.1).le, ht.2.le⟩
    have := hS _ htS _ (hSK hsS) (es.trans et.symm)
    exact absurd (hi ⟨ha.trans hs.1.le, (hs.2.trans hm2).le.trans hb⟩ ⟨(ha.trans hm1.le).trans ht.1.le, ht.2.le.trans hb⟩ this)
      (hs.2.trans ht.1).ne
  -- the change of clock
  have key : ∀ t ∈ Icc (0:ℝ) 1, ∃ u ∈ Icc (0:ℝ) 1, φ u = ψ t := fun t ht => hφ.surj (hψ.maps ht)
  choose! θ hθI hθ using key
  have hC : N62_7Fin.Clk θ := by
    refine ⟨fun s hs t ht hst' => ?_, fun t ht => hθI t ht, fun u hu => ?_⟩
    · rw [← hst.le_iff_le (hθI s hs) (hθI t ht), hθ s hs, hθ t ht]; exact hψ.mono hs ht hst'
    · obtain ⟨t, ht, e⟩ := hψ.surj (hφ.maps hu)
      exact ⟨t, ht, hst.injOn (hθI t ht) hu ((hθ t ht).trans e)⟩
  have hv : ∀ t ∈ Icc (0:ℝ) 1, P (c.run t) = P (F (θ t)) := fun t ht => by
    rw [← hφ.run _ (hθI t ht), hθ t ht, ← h]; exact (hψ.run t ht).symm
  have hag := agree (f := c.run) (F := F) hC hcc hF (G := {s | F s ∈ S}) hd
    (fun t ht hs => hS _ hs _ (hcr t ht) (hv t ht)) fun a b ha hab hb hr => by
      refine rest_of_countable hab (hcc.mono (Icc_subset_Icc ha hb)) (hfib (P (F (θ a)))) fun t ht => ?_
      have hI : t ∈ Icc (0:ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
      exact ⟨hcr t hI, by rw [hv t hI, hr t ht]⟩
  rw [← N62_7Fin.ofFun_run c]
  exact N62_7Fin.ofFun_reparam hF hC fun t ht => (hag t ht).symm

/-! ### One lift and its next sheet -/

variable {a b : Passage}

theorem str_of_core (h : Core a.pos b.pos) : Str a b :=
  ⟨h.lf, h.lg, h.lo, h.hi, h.n1, fun _ _ huv hs => by
    obtain ⟨s, t, hst, h1⟩ := sub_symm h.lf h.lg huv hs
    exact h.n1 s t hst h1⟩

/-- **A lift and its next sheet are two walls.** -/
theorem sec_next (h : Core a.pos b.pos) : Sec a (a.translate 1) := by
  have hS := str_of_core h
  have hl1 := proper_deck h.lf 1
  have hn : ¬ Shr a.pos (deck 1 ∘ a.pos) := fun hs => by
    obtain ⟨u, v, huv, h1⟩ := hs.squeeze h.lf h.lg hl1 h.lo h.hi
    exact h.n1 u v huv h1
  refine ⟨⟨h.lf, hl1, h.lo.trans h.hi, ⟨subset_rfl, subset_rfl⟩, fun u v huv hs => hn ⟨u, v, huv, hs⟩, fun u v huv hs => ?_⟩,
    .inr ⟨OrderIso.refl ℝ, rfl⟩⟩
  exact hn (Shr.swap hl1 h.lf ⟨u, v, huv, hs⟩)

/-- All sheets have the same projection. -/
theorem pj_translate (ha : ProperLine a.pos) (n : ℤ) : pj (a.translate n) = pj a := by
  show (a.translate n).packedLine.map expPacked = a.packedLine.map expPacked
  rw [exp_fun (a := a.translate n) (proper_deck ha n), exp_fun ha]
  refine N1_2.ofFun_congr fun t _ => ?_
  rw [N36_2Fin.arc_deck (j := n) (f := a.pos) (g := (a.translate n).pos) rfl, N36_2Fin.expPacked_dk]

theorem wal_next (ha : ProperLine a.pos) : wal a (a.translate 1) = fun _ => pj a := by
  funext s
  unfold wal
  rw [pj_translate ha 1]
  cases s <;> simp [Side.select]

/-- **The second line is off both walls** at a dense set of times. -/
theorem off_walls (h : Core a.pos b.pos) {x y : ℝ} (hxy : x < y) : ∃ s ∈ Ioo x y, b.pos s ∈ a.gapRegion (a.translate 1) := by
  have key : ∀ g : ℝ → ℂ, ProperLine g → (∀ s t : ℝ, s < t → ¬ b.pos '' Icc s t ⊆ range g) →
      IsOpen {s | b.pos s ∉ range g} ∧ Dense {s | b.pos s ∉ range g} := fun g hg hn => by
    refine ⟨(N77_1Fin.range_closed hg).isOpen_compl.preimage h.lg.cont, ?_⟩
    refine dense_iff_exists_between.2 fun {s t} hst => ?_
    by_contra hc
    push Not at hc
    obtain ⟨s', h1, h2⟩ := exists_between hst
    obtain ⟨t', h3, h4⟩ := exists_between h2
    refine hn s' t' h3 ?_
    rintro _ ⟨u, hu, rfl⟩
    by_contra hu'
    exact (hc u hu' (h1.trans_le hu.1)).not_gt (hu.2.trans_lt h4)
  obtain ⟨o1, d1⟩ := key a.pos h.lf (str_of_core h).nc
  obtain ⟨o2, d2⟩ := key (deck 1 ∘ a.pos) (proper_deck h.lf 1) h.n2
  obtain ⟨s, ⟨h1, h2⟩, h3⟩ := (d1.inter_of_isOpen_left d2 o1).exists_between hxy
  exact ⟨s, h3, by
    by_contra hn
    exact h1 (mem_range_of_notMem h.lf hn (h.lo.up h.lg s)), by
    by_contra hn
    exact h2 (mem_range_of_notMem (proper_deck h.lf 1) (h.hi.down h.lg s) hn)⟩

end MoT.S16C2
