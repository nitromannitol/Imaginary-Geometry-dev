import IGBlueprint.Lib.N69_1FinNst
import IGBlueprint.Lib.N29_8PlaneEnds

/-!
# Node 69.1: the chart of a chamber and the map of its lens

`Grm.cel`: the two ends of the lens of a chamber are the two ends of the chamber. `Grm.mat`: the chart in the logarithmic coordinate is the lifted map of the lens
after a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Function
open scoped Real

namespace IGBlueprint.Lib.N69_1Fin
open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N29_5Fin (pk continuous_pk lineArc Cell Below)
open IGBlueprint.Lib.N29_8Geo (il il_mem lt_il il_mono)
open IGBlueprint.Lib.N29_7Fin (LiftOK)
open IGBlueprint.Lib.N48_4Fin (Cof)

variable {u : ℂ} {Z : BankPair} {X : Curve} {a c : Passage} {m : ℤ} {b T T' : ℝ} {κ : Side → ℝ → ℝ} {C : Chamber} {l e : Side → ℝ} {f : SphereMap}
  {j : Lens}

/-- The inverse of a lens at any boundary point. -/
theorem inl_tend' (hv : j.valid) (hL : LiftOK j) {q : Sph} (hq : q ∈ closure half) {v : ℂ} (hqv : j.chart q = packed v) {ι : Type*} {F : Filter ι} {Φ : ι → ℂ}
    (hΦ : Tendsto Φ F (𝓝 v)) (hm : ∀ᶠ i in F, Φ i ∈ points j.dom) : Tendsto (fun i => inl j (Φ i)) F (𝓝 q) := by
  have hc := N54_1Fin.inverse_cont ch_cpt hv.2.2.1 hv.2.2.2.1.injOn
  have h2 : packed v ∈ j.chart '' closure half := ⟨_, hq, hqv⟩
  have h3 := (hc _ h2)
  have h4 : Tendsto (fun i => packed (Φ i)) F (𝓝[j.chart '' closure half] (packed v)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((OnePoint.continuous_coe.comp continuous_pk).tendsto _).comp hΦ, ?_⟩
    filter_upwards [hm] with i hi
    obtain ⟨w, hw, e⟩ := hL.surj hi
    have hw0 : w ∈ closure H \ {0} := ⟨subset_closure hw, fun h => by rw [h] at hw; exact lt_irrefl (0:ℝ) hw⟩
    exact ⟨pt w, subset_closure ⟨w, hw, rfl⟩, by rw [← e]; exact hL.chart w hw0⟩
  have h5 := h3.tendsto.comp h4
  have h6 : Function.invFunOn j.chart (closure half) (packed v) = q := by rw [← hqv]; exact hv.2.2.2.1.injOn.leftInvOn_invFunOn hq
  rwa [h6] at h5

namespace Grm
variable (G : Grm u Z X a c m b T T' κ)
include G

/-- An inner point of an arc of a chamber is on the other line at no time. -/
theorem nocon (E : Erl Z C T l e) (hf : Z.fits C f) {t : ℝ} (ht : t ∈ Ioo (l .right) (e .right)) : a.pos (κ .right t) ∉ range c.pos := by
  rintro ⟨y, hy⟩
  have hm := G.m0 E hf
  have ht0 := sub E (Ioo_subset_Icc_self ht)
  have h1 : (sh a c m .left y).re < b := by
    have h2 := G.low .right t ht0
    show (deck m (c.pos y)).re < b
    rw [hy]
    have : (a.pos (κ .right t)).re < b - 1 := h2
    simp [deck]; linarith
  obtain ⟨t', ht', rfl⟩ := G.sur .left y h1
  have h3 : (Z .left).run t' = (Z .right).run t := by
    rw [(G.run .left t' ht').2, (G.run .right t (G.sub' ht0)).2]
    show pt (Mm u (deck m (c.pos (κ .left t')))) = pt (Mm u (a.pos (κ .right t)))
    rw [hy, hm]; simp [deck]
  have hW := N64_5Fin.weak_of G.occ.1.1
  refine N47_2Fin.edge_free hW.simple hW.order E.disk (s := .right) (w := (Z .right).run t) (by rw [E.op]; exact ⟨t, ht, rfl⟩) ⟨?_, ?_⟩
  · rw [← h3]; exact N47_2Fin.run_mem _ ⟨ht'.1.le, (ht'.2.trans G.T1).le⟩
  · exact N47_2Fin.run_mem _ ⟨ht0.1.le, ((G.sub' ht0).2.trans G.T1).le⟩

/-- A common point of the two banks is a contact of the lines. -/
theorem con (h0 : m = 0) {t t' : ℝ} (ht : t ∈ Ioo 0 T') (ht' : t' ∈ Ioo 0 T') (h : (Z .right).run t = (Z .left).run t') :
    a.pos (κ .right t) = c.pos (κ .left t') := by
  have h1 := (G.lgr (s := .right) ht).2
  have h2 := (G.lgr (s := .left) ht').2
  rw [h, h2] at h1
  have h3 : deck m (c.pos (κ .left t')) = a.pos (κ .right t) := h1
  rw [← h3, h0]; simp [deck]

/-- **The ends of the lens.** -/
theorem cel (E : Erl Z C T l e) (hf : Z.fits C f) (hj : j.incident a c) (hd : points j.dom = Lc u f '' H) :
    Cof a c j (il (κ .right (l .right))) (il (κ .right (e .right))) (il (κ .left (l .left))) (il (κ .left (e .left))) := by
  have H := G.pr
  have hm := G.m0 E hf
  obtain ⟨p, q, N, hp, -⟩ := G.nst E hf
  obtain ⟨s₀, s₁, t₀, t₁, hC, e1, e2, e3⟩ := N40_4Fin.cell_of_incident H.la H.lc H.h1 hj
  have tI : ∀ {s : Side} {t : ℝ}, t ∈ Icc (l s) (e s) → t ∈ Ioo 0 T' := fun ht => G.sub' (sub E ht)
  have II : ∀ {t : ℝ}, t ∈ Ioo 0 T' → t ∈ Icc (0:ℝ) 1 := fun ht => ⟨ht.1.le, (ht.2.trans G.T1).le⟩
  have le : ∀ s, l s ∈ Icc (l s) (e s) ∧ e s ∈ Icc (l s) (e s) := fun s => ⟨⟨le_rfl, (E.le s).le⟩, ⟨(E.le s).le, le_rfl⟩⟩
  have c1 := G.con hm (tI (le .right).1) (tI (le .left).1) ((E.rl _).trans (E.rl _).symm)
  have c2 := G.con hm (tI (le .right).2) (tI (le .left).2) ((E.re _).trans (E.re _).symm)
  -- the arc is in the cell
  have hin : ∀ t ∈ Ioo (l .right) (e .right), il (κ .right t) ∈ Ioo s₀ s₁ := fun t ht => by
    obtain ⟨x, hx, ex⟩ := E.bnk' hf ht
    have ex' : f (realPt x) = (Z .right).run t := by rw [← ex]; congr 2; simp [Side.sign]
    obtain ⟨r, hr, h1, h2⟩ := hp x hx
    have h3 : r = t := (N64_5Fin.weak_of G.occ.1.1).simple .right (II (tI (Ioo_subset_Icc_self hr))) (II (tI (Ioo_subset_Icc_self ht))) (h2.symm.trans ex')
    have h4 : a.pos (κ .right t) ∈ closure (Lc u f '' IGBlueprint.H) := by rw [← h3, ← h1]; exact N.clos (N.right x hx)
    rw [← hd] at h4
    have h5 : pk (a.pos (κ .right t)) ∈ closure (InteractingSLE.WangWu.jordanIn (N29_5Fin.loop a.pos c.pos s₀ s₁ t₀ t₁)) := by
      have h6 : MapsTo pk (points j.dom) (InteractingSLE.WangWu.jordanIn (N29_5Fin.loop a.pos c.pos s₀ s₁ t₀ t₁)) := fun z hz => by
        have h7 : packed z ∈ j.room := ⟨z, hz, rfl⟩
        rw [e3] at h7
        obtain ⟨w, hw, ew⟩ := h7
        have e8 : w = pk z := OnePoint.coe_injective ew
        exact e8 ▸ hw
      exact h6.closure continuous_pk h4
    rw [pk_line] at h5
    have hn := N54_2Fin.arc_ne (G.nocon E hf ht)
    have h2 := hC.mem_times H.la H.la H.lc (N29_5Fin.Below.refl _) H.h1 hC.s0I hC.s1I hC.slt rfl rfl (Ioo_subset_Icc_self (il_mem _)) h5
    exact ⟨lt_of_le_of_ne h2.1 fun e => hn _ hC.t0I (e ▸ hC.opening), lt_of_le_of_ne h2.2 fun e => hn _ hC.t1I (e ▸ hC.closing)⟩
  have key : ∀ x ∈ Ioo (κ .right (l .right)) (κ .right (e .right)), (a.pos x).re < b → il x ∈ Ioo s₀ s₁ := fun x hx hb => by
    obtain ⟨t, ht, rfl⟩ := G.sur .right x hb
    exact hin t ⟨(G.km .right).lt_iff_lt (tI (le .right).1) ht |>.1 hx.1, (G.km .right).lt_iff_lt ht (tI (le .right).2) |>.1 hx.2⟩
  have hlt : κ .right (l .right) < κ .right (e .right) := G.km .right (tI (le .right).1) (tI (le .right).2) (E.le _)
  have near : ∀ {t : ℝ}, t ∈ Ioo 0 T → ∀ᶠ x in 𝓝 (κ .right t), (a.pos x).re < b := fun ht => by
    have h1 : (a.pos (κ .right _)).re < b - 1 := G.low .right _ ht
    exact (Complex.continuous_re.comp H.la.cont).continuousAt.eventually (gt_mem_nhds (by show (a.pos _).re < b; linarith))
  obtain ⟨x₀, hx₀⟩ := exists_between (E.le .right)
  have h0 := hin x₀ hx₀
  have k1 := il_mono (G.km .right (tI (le .right).1) (tI (Ioo_subset_Icc_self hx₀)) hx₀.1)
  have k2 := il_mono (G.km .right (tI (Ioo_subset_Icc_self hx₀)) (tI (le .right).2) hx₀.2)
  have hcl : ∀ {t t' : ℝ}, a.pos (κ .right t) = c.pos (κ .left t') → lineArc a.pos (il (κ .right t)) = lineArc c.pos (il (κ .left t')) := fun h => by
    rw [← pk_line, ← pk_line, h]
  have g0 : il (κ .right (l .right)) = s₀ := by
    rcases lt_trichotomy (il (κ .right (l .right))) s₀ with h | h | h
    · exfalso
      have h1 : ∀ᶠ x in 𝓝 (κ .right (l .right)), il x < s₀ := N29_8Geo.il_cont.continuousAt.eventually (gt_mem_nhds h)
      obtain ⟨x, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := (((((near (sub E (le .right).1)).and h1).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT hlt)).and self_mem_nhdsWithin).exists
      exact absurd (key x h4 h2).1 (not_lt.2 h3.le)
    · exact h
    · exact absurd (hcl c1) (hC.free _ ⟨h, k1.trans h0.2⟩ _ (Ioo_subset_Icc_self (il_mem _)))
  have g1 : il (κ .right (e .right)) = s₁ := by
    rcases lt_trichotomy (il (κ .right (e .right))) s₁ with h | h | h
    · exact absurd (hcl c2) (hC.free _ ⟨h0.1.trans k2, h⟩ _ (Ioo_subset_Icc_self (il_mem _)))
    · exact h
    · exfalso
      have h1 : ∀ᶠ x in 𝓝 (κ .right (e .right)), s₁ < il x := N29_8Geo.il_cont.continuousAt.eventually (lt_mem_nhds h)
      obtain ⟨x, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := (((((near (sub E (le .right).2)).and h1).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT hlt)).and self_mem_nhdsWithin).exists
      exact absurd (key x h4 h2).2 (not_lt.2 h3.le)
  have g2 : il (κ .left (l .left)) = t₀ := N29_5Fin.lineArc_injOn H.lc (Ioo_subset_Icc_self (il_mem _)) hC.t0I (by rw [← hcl c1, g0, hC.opening])
  have g3 : il (κ .left (e .left)) = t₁ := N29_5Fin.lineArc_injOn H.lc (Ioo_subset_Icc_self (il_mem _)) hC.t1I (by rw [← hcl c2, g1, hC.closing])
  rw [g0, g1, g2, g3]
  exact ⟨hC, e1, e2, e3⟩

/-- **The chart is the map of the lens after a dilation.** -/
theorem mat (E : Erl Z C T l e) (hf : Z.fits C f) (hj : j.incident a c) (hd : points j.dom = Lc u f '' H) :
    ∃ r > 0, ∀ z ∈ H, Lc u f z = j.liftMap ((r : ℝ) * z) := by
  obtain ⟨hL, -⟩ := N29_7Fin.exists_walls G.pr.la G.pr.lc hj.1 hj.2.2
  have hC := G.cel E hf hj hd
  have h0 : ∀ z ∈ H, z ∈ closure H \ {0} := fun z hz => ⟨subset_closure hz, fun h => by rw [h] at hz; exact lt_irrefl (0:ℝ) hz⟩
  have hbj : BijOn j.liftMap H (Lc u f '' H) := hd ▸ ⟨hL.maps, hL.inj.mono h0, hL.surj⟩
  obtain ⟨α, β, γ, δ, hdet, hM⟩ := N29_8Plane.exists_mob (G.diffL E.disk hf) (G.injL E.disk hf).bijOn_image hL.diff hbj
  have hm : MapsTo (Lc u f) H (points j.dom) := fun z hz => hd ▸ ⟨z, hz, rfl⟩
  have key : ∀ z ∈ H, QuantumZipper.CA.realMobius α β γ δ z = value (inl j (Lc u f z)) := fun z hz => by
    obtain ⟨h1, h2⟩ := hM z hz
    rw [h2, inl_lift hj.1 hL (h0 _ h1)]; rfl
  have le : ∀ s, l s ∈ Icc (l s) (e s) ∧ e s ∈ Icc (l s) (e s) := fun s => ⟨⟨le_rfl, (E.le s).le⟩, ⟨(E.le s).le, le_rfl⟩⟩
  have i0 : pt 0 ∈ closure half := N6_6.pt_zero_mem_closure_half
  have ip : pole ∈ closure half := N17_2Chart.pole_mem
  set z : ℝ → ℂ := fun t => (t : ℂ) * Complex.I with hz
  have zH : ∀ {t : ℝ}, 0 < t → z t ∈ H := fun {t} ht => by show 0 < ((t : ℂ) * Complex.I).im; simpa using ht
  have zc : Continuous z := by rw [hz]; fun_prop
  have zn : ∀ t : ℝ, ‖z t‖ = |t| := fun t => by simp [hz]
  have z1 : ∀ᶠ t in 𝓝[>] (0:ℝ), z t ∈ H := by filter_upwards [self_mem_nhdsWithin] with t ht using zH ht
  have z2 : ∀ᶠ t in (atTop : Filter ℝ), z t ∈ H := by filter_upwards [eventually_gt_atTop 0] with t ht using zH ht
  have z3 : Tendsto z (𝓝[>] 0) (𝓝 0) := by
    have := (zc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [hz] using this
  have z4 : Tendsto (fun t => ‖z t‖) atTop atTop := by simp only [zn]; exact tendsto_abs_atTop_atTop
  -- at the entry
  have a1 : Tendsto (fun t => inl j (Lc u f (z t))) (𝓝[>] 0) (𝓝 (pt 0)) :=
    inl_tend' hj.1 hL i0 (hC.en.trans (by rw [← pk_line]; rfl)) (G.limB E hf z1 i0
      ((OnePoint.continuous_coe.tendsto _).comp z3) (s := .right) (le .right).1 (hf.1.1.2.1.trans (E.rl _).symm))
      (by filter_upwards [z1] with t ht using hm ht)
  have a2 : Tendsto (fun t => QuantumZipper.CA.realMobius α β γ δ (z t)) (𝓝[>] 0) (𝓝 0) :=
    (value_tend a1).congr' (by filter_upwards [z1] with t ht using (key _ ht).symm)
  -- at the exit
  have b1 : Tendsto (fun t => inl j (Lc u f (z t))) atTop (𝓝 pole) :=
    inl_tend' hj.1 hL ip (hC.ex.trans (by rw [← pk_line]; rfl)) (G.limB E hf z2 ip
      (N1_1.tendsto_pole_of_norm z4) (s := .right) (le .right).2 (hf.1.1.2.2.trans (E.re _).symm))
      (by filter_upwards [z2] with t ht using hm ht)
  have b2 : Tendsto (fun t => ‖QuantumZipper.CA.realMobius α β γ δ (z t)‖) atTop atTop := by
    refine tendsto_atTop.2 fun R => ?_
    have h3 : (pt '' closedBall (0:ℂ) R)ᶜ ∈ 𝓝 pole :=
      ((isCompact_closedBall (0:ℂ) R).image OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds fun ⟨w, _, hw⟩ => OnePoint.coe_ne_infty w hw
    filter_upwards [b1.eventually h3, z2] with t h4 h5
    by_contra hn
    refine h4 ⟨QuantumZipper.CA.realMobius α β γ δ (z t), by simpa using (not_le.1 hn).le, ?_⟩
    obtain ⟨h1, h2⟩ := hM _ h5
    rw [h2, inl_lift hj.1 hL (h0 _ h1)]
  obtain ⟨r, hr, h3⟩ := N29_8Plane.mob_dil hdet z1 z3 a2 z2 z4 b2
  exact ⟨r, hr, fun z hz => by rw [(hM z hz).2, h3 z hz]⟩

end Grm

end IGBlueprint.Lib.N69_1Fin
