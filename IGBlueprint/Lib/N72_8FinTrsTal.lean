import IGBlueprint.Lib.N72_8FinTrsHgt
import IGBlueprint.Lib.N72_8FinTrsClk
import IGBlueprint.Lib.N72_8FinTsrDefs

/-!
# Node 72.8, `RestStep`: the restart of a ride

`tail_of`: a real ride, and a cut of the sample shortly before the contact. The rest of the sample beyond the cut is a `Tail`, in the chart of the ride after the chart of the past.
The set `N` is the part of the preimage of the half disc of the ride without the points which go to old contacts with the line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real

namespace IGBlueprint.Lib.N72_8Fin.Trs

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N42_1Fin
open IGBlueprint.Lib.N27_4Fin (zipMap zipArg)
open IGBlueprint.Lib.N59_1Fin (real_mem)
open IGBlueprint.Lib.N62_8Fin (Sample later)
open IGBlueprint.Lib.N72_8Fin.Tlg (Smp)
open IGBlueprint.Lib.N72_8Fin.Tsn (RealRide Tail Stem)
open QuantumZipper (Hbar)

variable {k : ℝ} {C : Set Sample} {w : Word} {X Z : Stage} {h : HField} {s : ℝ≥0} {W : Window} {g : Fld W} {A : ℝ → ℂ} {t a₀ x₀ ρ ε : ℝ} {Φ : ℂ → ℂ} {a : ℂ → ℝ}
  {κ : ℝ → ℝ} {τ : ℝ → ℝ≥0} {l r : ℝ}

/-- The field of the restart in the chart of the ride. -/
theorem fld_of (Cu : Cut w X s) (Rd : RealRide k g A t w X h Φ a a₀ x₀ ρ ε κ) {V : Set ℂ} (hV : IsOpen V) (hVH : V ⊆ H) (hVb : MapsTo (zipMap X s) V (H ∩ ball (x₀ : ℂ) ρ)) :
    restrictField (win V) (X.active k h s) = coordField (win V) (Φ ∘ zipMap X s) (fun z => a (zipMap X s z) + zipArg X s z) (chi k) g := by
  have hP := Cu.plate
  have pV : points (win V) = V := hV.interior_eq
  have pB : points (win (H ∩ ball (x₀ : ℂ) ρ)) = H ∩ ball (x₀ : ℂ) ρ := (N59_2Fin.isOpen_uh.inter isOpen_ball).interior_eq
  have hw : win V ≤ hWin := by show points _ ⊆ H; rw [pV]; exact hVH
  have hw' : win (H ∩ ball (x₀ : ℂ) ρ) ≤ hWin := by show points _ ⊆ H; rw [pB]; exact inter_subset_left
  have d1 : DifferentiableOn ℂ (zipMap X s) (points (win V)) := by rw [pV]; exact hP.hol.mono hVH
  have i1 : InjOn (zipMap X s) (points (win V)) := by rw [pV]; exact hP.inj.mono hVH
  have m1 : MapsTo (zipMap X s) (points (win V)) (points (win (H ∩ ball (x₀ : ℂ) ρ))) := by rw [pV, pB]; exact hVb
  have a1 : ContinuousOn (zipArg X s) (points (win V)) := by rw [pV]; exact hP.lift.1.mono hVH
  rw [← N63_6Fin.active_eq Cu.reg Cu.lt.le h]
  have e1 : restrictField (win V) (coordField hWin (zipMap X s) (zipArg X s) (chi k) h) = coordField (win V) (zipMap X s) (zipArg X s) (chi k) h :=
    N21_2.restrictField_pullAdd (U := hWin) (V := hWin) hw hP.hol hP.inj hP.up (continuousOn_const.mul hP.lift.1) h
  rw [e1, ← N14_1.coordField_restrict_ambient hw' (chi k) d1 i1 m1 a1 h, Rd.fld]
  exact N14_1.coordField_comp_on (chi k) (by rw [pB]; exact Rd.diff) (by rw [pB]; exact Rd.inj.mono (inter_subset_inter_left _ fun z hz => le_of_lt (show 0 < z.im from hz)))
    (by rw [pB]; exact Rd.maps) (by rw [pB]; exact Rd.lift.1) d1 i1 m1 a1 (fun _ _ => rfl) (fun _ _ => rfl) g

/-- **The rest of a ride beyond a cut.** -/
theorem tail_of (hk : flowing k) (hX : Smp C k w X h) (Cu : Cut w X s) (R : N43_1Fin.Rst X (later X w s) s) (hZ : Z.path = (later X w s).path) (hW : points W ⊆ H)
    (Rd : RealRide k g A t w X h Φ a a₀ x₀ ρ ε κ) (D : N27_4Fin.Rides (boundaryPassage 0 0 X.path) X.η X.life τ) (hτ : ∀ r ∈ Ico (0 : ℝ) 1, X.path.run r = pt (X.η (τ r)))
    (h0l : 0 < l) (hlt : l < t) (htr : t < r) (hr1 : r < 1) (hI : Icc l r ⊆ Icc (t - ε) (t + ε)) (hs : s < τ (κ l)) (hb : ∀ q ∈ Icc s (τ (κ r)), X.η q ∈ ball (x₀ : ℂ) ρ) :
    ∃ Ψ α N κ', Tail k g A t a₀ (w.heights k x₀) (X.reword w s) Z (X.active k h s) Ψ α N κ' l r ∧ ∀ z ∈ N, 0 ≤ z.im → Ψ z ∈ Φ '' ({z | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ) := by
  have reg := Cu.reg
  have hP := Cu.plate
  have hS := Cu.slit
  have hlr : l ≤ r := (hlt.trans htr).le
  have mr : r ∈ Icc l r := ⟨hlr, le_rfl⟩
  obtain ⟨κ', c1, c2, c3, c4, c5, c6, c7⟩ := exists_clock reg R D hlr (Rd.clk.mono hI) (Rd.mono.mono hI) (Rd.mem.mono_left hI) hs
  rw [← hZ] at c4 c5 c6 c7
  set G := zipMap X s with hG
  have hrest : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ (later X w s).life → G ((later X w s).η u) = X.η (s + u) := fun u hu => Rid.zip_rest reg R hu
  have hZu : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ (later X w s).life → 0 ≤ ((later X w s).η u).im := fun u hu => R.gb.2.1 u hu
  have hlife : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ (later X w s).life → ((s + u : ℝ≥0) : ℝ≥0∞) ≤ X.life := fun u hu => by
    rw [R.life] at hu; rw [ENNReal.coe_add]
    exact (add_le_add_right hu _).trans (add_tsub_cancel_of_le R.lt.le).le
  -- the old contacts
  set K : Set ℂ := X.η '' Icc 0 s with hK
  set K₀ : Set ℂ := K ∩ {z | z.im = 0} with hK₀
  have hKc : IsClosed K₀ := hS.closed.inter (isClosed_eq Complex.continuous_im continuous_const)
  have fresh : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ (later X w s).life → u ≠ 0 → X.η (s + u) ∉ K := fun u hu h0 => by
    rintro ⟨q, hq, e⟩
    have h1 := reg.inj ((ENNReal.coe_le_coe.2 hq.2).trans Cu.lt.le) (hlife u hu) e
    have h2 : s + u ≤ s := h1 ▸ hq.2
    exact h0 (le_antisymm (by simpa using h2) bot_le)
  have fresh₀ : ∀ u : ℝ≥0, (u : ℝ≥0∞) ≤ (later X w s).life → X.η (s + u) ∉ K₀ := fun u hu hn => by
    rcases eq_or_ne u 0 with h0 | h0
    · rw [h0, add_zero] at hn
      exact (show 0 < (X.η s).im from Cu.up).ne' hn.2
    · exact fresh u hu h0 hn.1
  obtain ⟨N, hN, hNe⟩ := continuousOn_iff'.1 hP.cont (ball (x₀ : ℂ) ρ \ K₀) (isOpen_ball.sdiff hKc)
  have inN : ∀ {z : ℂ}, 0 ≤ z.im → G z ∈ ball (x₀ : ℂ) ρ → G z ∉ K₀ → z ∈ N := fun hz h1 h2 => (hNe.subset ⟨⟨h1, h2⟩, hz⟩).1
  have ofN : ∀ {z : ℂ}, z ∈ N → 0 ≤ z.im → G z ∈ {z : ℂ | 0 ≤ z.im} ∩ ball (x₀ : ℂ) ρ ∧ G z ∉ K₀ := fun hz h0 => by
    have h1 := (hNe.symm.subset ⟨hz, h0⟩).1
    exact ⟨⟨hP.maps h0, h1.1⟩, h1.2⟩
  have up : ∀ {z : ℂ}, z ∈ H → 0 ≤ z.im := fun hz => le_of_lt (show 0 < Complex.im _ from hz)
  have hNH : IsOpen (N ∩ H) := hN.inter N59_2Fin.isOpen_uh
  have mb : MapsTo G (N ∩ H) (H ∩ ball (x₀ : ℂ) ρ) := fun z hz => ⟨hP.up hz.2, (ofN hz.1 (up hz.2)).1.2⟩
  -- the interval of the ride
  have real_ball : ∀ {z : ℝ}, (z : ℂ) ∈ ball (x₀ : ℂ) ρ → z ∈ Ioo (x₀ - ρ) (x₀ + ρ) := fun {z} hz => by
    rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt] at hz
    exact ⟨by linarith, by linarith⟩
  have m0 : x₀ ∈ Ioo (x₀ - ρ) (x₀ + ρ) := ⟨by linarith [Rd.rad], by linarith [Rd.rad]⟩
  have nomark : ∀ x ∈ Ioo (x₀ - ρ) (x₀ + ρ), x ∉ w.marks := fun x hx => (Rd.real x hx).2.2
  -- the two kinds of points of the line
  have two : ∀ x : ℝ, (x : ℂ) ∈ N → x ≠ 0 → G x ∈ H ∨ ∃ z : ℝ, G x = z ∧ (z : ℂ) ∉ K ∧ z ∈ Ioo (x₀ - ρ) (x₀ + ρ) := fun x hx _ => by
    obtain ⟨h1, h2⟩ := ofN hx (by simp)
    rcases (show 0 ≤ (G x).im from h1.1).eq_or_lt with h3 | h3
    · have h4 : G x = ((G x).re : ℂ) := Complex.ext (by simp) (by simp [← h3])
      exact Or.inr ⟨(G x).re, h4, fun h5 => h2 ⟨by rw [h4]; exact h5, h3.symm⟩, real_ball (by rw [← h4]; exact h1.2)⟩
    · exact Or.inl h3
  have hT : (τ (κ t) : ℝ≥0∞) < X.life := D.lt _ ⟨(Rd.mem ⟨by linarith [Rd.eps], by linarith [Rd.eps]⟩).1.le, (Rd.mem ⟨by linarith [Rd.eps], by linarith [Rd.eps]⟩).2⟩
  have hκt : κ t ∈ Ioo (0 : ℝ) 1 := Rd.mem ⟨by linarith [Rd.eps], by linarith [Rd.eps]⟩
  have hTe : X.η (τ (κ t)) = x₀ := OnePoint.coe_injective ((hτ _ ⟨hκt.1.le, hκt.2⟩).symm.trans Rd.at_)
  have hT0 : 0 < τ (κ t) := by have := D.mono ⟨le_rfl, one_pos⟩ ⟨hκt.1.le, hκt.2⟩ hκt.1; rwa [D.zero] at this
  obtain ⟨ab1, ab2⟩ := above hk hX hT0 hT Rd.rad Rd.root hTe nomark
  refine ⟨Φ ∘ G, fun z => a (G z) + zipArg X s z, N, κ', ?_, fun z hz h0 => ⟨G z, (ofN hz h0).1, rfl⟩⟩
  refine
    { opening := Cu.opening
      opn := hN
      zero := inN (by simp) ?_ ?_
      marks := fun x hx hx0 => ?_
      hgt := fun x hx hx0 => ?_
      time := c3 mr
      start := c6
      simple := c7
      path := fun o ho => ?_
      cont := Rd.cont.comp (hP.cont.mono inter_subset_right) fun z hz => (ofN hz.1 hz.2).1
      diff := Rd.diff.comp (hP.hol.mono inter_subset_right) mb
      inj := Rd.inj.comp (hP.inj.mono inter_subset_right) fun z hz => (ofN hz.1 (up hz.2)).1
      maps := Rd.maps.comp mb
      lift := N14_1.lift_comp_on hNH (N59_2Fin.isOpen_uh.inter isOpen_ball) Rd.diff (hP.hol.mono inter_subset_right) mb Rd.lift ⟨hP.lift.1.mono inter_subset_right, fun z hz => hP.lift.2 z hz.2⟩
      fld := fld_of Cu Rd hNH inter_subset_right mb
      low := h0l
      left := hlt
      right := htr
      high := hr1
      clk := c1
      mono := c2
      mem := c3
      run := fun o ho => ?_
      real := fun x hx hx0 => ?_
      off := fun o ho x hx0 he => ?_ }
  · rw [hG, Cu.tip]; exact hb s ⟨le_rfl, hs.le.trans (D.mono.monotoneOn ⟨(Rd.mem (hI ⟨le_rfl, hlr⟩)).1.le, (Rd.mem (hI ⟨le_rfl, hlr⟩)).2⟩
      ⟨(Rd.mem (hI mr)).1.le, (Rd.mem (hI mr)).2⟩ (Rd.mono.monotoneOn (hI ⟨le_rfl, hlr⟩) (hI mr) hlr))⟩
  · rw [hG, Cu.tip]; exact fun h1 => (show 0 < (X.η s).im from Cu.up).ne' h1.2
  · rcases two x hx hx0 with h1 | ⟨z, h1, h2, h3⟩
    · exact (Cu.word_up (k := k) hx0 h1).1
    · exact (Cu.word_free (k := k) hx0 h1 h2 (nomark z h3)).2.1
  · rcases two x hx hx0 with h1 | ⟨z, h1, h2, h3⟩
    · exact Or.inl (Cu.word_up hx0 h1).2
    · obtain ⟨⟨e, he1, he2⟩, -, h4⟩ := Cu.word_free (k := k) hx0 h1 h2 (nomark z h3)
      refine Or.inr ⟨h4.trans (hgt_const nomark h3 m0), fun hneg => ab1 ?_, fun hp => ab2 ?_⟩
      all_goals
        have h5 : 0 < e.sign * x := he1
        have h6 : 0 < e.sign * z := he2
        have h7 := Rd.root
        by_contra hc
        cases e <;> simp only [Side.sign] at h5 h6
        all_goals first
          | linarith
          | (rw [abs_of_nonneg (by linarith)] at h7; linarith [h3.1, h3.2])
          | (rw [abs_of_nonpos (by linarith)] at h7; linarith [h3.1, h3.2])
  · obtain ⟨u, u1, u2, u3⟩ := c5 o ho
    refine ⟨_, inN (hZu u u2) ?_ ?_, hZu u u2, u1⟩
    · rw [hrest u u2]; exact hb _ ⟨le_self_add, u3⟩
    · rw [hrest u u2]; exact fresh₀ u u2
  · obtain ⟨u, u1, u2, u3⟩ := c4 o ho
    obtain ⟨z, z1, z2, z3⟩ := Rd.run o (hI ho)
    have h1 := Rd.mem (hI ho)
    rw [hτ _ ⟨h1.1.le, h1.2⟩] at z2
    rw [z3, u1]
    show Φ z = Φ (G ((later X w s).η u))
    rw [hrest u u2, u3, ← OnePoint.coe_injective z2]
  · rcases two x hx hx0 with h1 | ⟨z, h1, h2, h3⟩
    · exact Or.inl (hW (Rd.maps ⟨h1, (ofN hx (by simp)).1.2⟩))
    · right
      obtain ⟨-, -, h4⟩ := Cu.word_free (k := k) hx0 h1 h2 (nomark z h3)
      have hc : ContinuousWithinAt G Hbar (x : ℂ) := hP.cont _ (real_mem x)
      refine ⟨h4.trans (hgt_const nomark h3 m0), ?_, ?_⟩
      · have h5 : Tendsto (zipArg X s) (𝓝[H] (x : ℂ)) (𝓝 0) := hS.flat x hx0 (by rw [h1]; exact h2)
        have h6 : Tendsto G (𝓝[H] (x : ℂ)) (𝓝[H] (z : ℂ)) := by
          refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
          · rw [← h1]; exact hc.tendsto.mono_left (nhdsWithin_mono _ fun y hy => up hy)
          · filter_upwards [self_mem_nhdsWithin] with y hy using hP.up hy
        have h7 := ((Rd.real z h3).2.1.comp h6).add h5
        rwa [add_zero] at h7
      · have h5 : Tendsto (fun x' : ℝ => G x') (𝓝 x) (𝓝 (z : ℂ)) := by
          rw [← h1]
          exact hc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨Complex.continuous_ofReal.tendsto x, Eventually.of_forall fun y => real_mem y⟩)
        have hzb : (z : ℂ) ∈ ball (x₀ : ℂ) ρ := by rw [← h1]; exact (ofN hx (by simp)).1.2
        filter_upwards [h5.eventually (hS.closed.isOpen_compl.mem_nhds h2), h5.eventually (isOpen_ball.mem_nhds hzb)] with x' h6 h7
        have h8 := (hS.free_real h6).2.1
        have h9 : G x' = ((G x').re : ℂ) := Complex.ext (by simp) (by simp only [Complex.ofReal_im]; exact h8)
        show (Φ (G x')).im = 0
        rw [h9] at h7 ⊢
        exact (Rd.real _ (real_ball h7)).1
  · obtain ⟨u, u1, u2, u3⟩ := c5 o ho
    have h1 : (later X w s).η u = x := OnePoint.coe_injective (u1.symm.trans he)
    have h2 : u ≠ 0 := fun h0 => by
      rw [h0, R.gb.1.1] at h1
      exact hx0 (Complex.ofReal_eq_zero.1 h1.symm)
    have h3 := hrest u u2
    rw [h1] at h3
    have h4 := fresh u u2 h2
    have h7 := hb _ ⟨le_self_add, u3⟩
    rw [← h3] at h4 h7
    have h8 := (hS.free_real h4).2.1
    have h9 : G x = ((G x).re : ℂ) := Complex.ext (by simp) (by simp only [Complex.ofReal_im]; exact h8)
    show (Φ (G x)).im = 0
    rw [h9] at h7 ⊢
    exact (Rd.real _ (real_ball h7)).1

end IGBlueprint.Lib.N72_8Fin.Trs
