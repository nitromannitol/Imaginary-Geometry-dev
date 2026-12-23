import IGBlueprint.Lib.N50_2FinJoi
import IGBlueprint.Lib.N50_2FinPmt
import IGBlueprint.Lib.N50_2FinMon

/-!
# Node 50.2: two bands which meet at a cut are the parts of one band

`exists_join`: two simple curves which meet in one end only are the two parts of one simple curve. `exists_jn`: hence two bands along the two
parts of a path, which meet in the point of the cut only, are the parts of one band (`Jn`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace IGBlueprint.Lib.N50_2Fin

open IGBlueprint IGBlueprint.Lib
open IGBlueprint.Lib.N47_2Fin
open IGBlueprint.Lib.N57_1Fin (Cut)
open IGBlueprint.Lib.N57_2Fin (Rest)

local notation "I" => unitInterval

/-- The inverse of the clock. -/
theorem Pm.inv {X : Curve} {r : ℝ → Sph} {p q : ℝ} {φ : ℝ → ℝ} (h : Pm X r p q φ) : ∃ τ, Mon τ 0 1 p q ∧ StrictMonoOn τ I ∧
    (∀ t ∈ Icc p q, τ (φ t) = t) ∧ ∀ u ∈ I, X.run u = r (τ u) := by
  have hinv : ∀ u ∈ I, Function.invFunOn φ (Icc p q) u ∈ Icc p q ∧ φ (Function.invFunOn φ (Icc p q) u) = u := fun u hu =>
    ⟨Function.invFunOn_mem (h.surj hu), Function.invFunOn_eq (h.surj hu)⟩
  have hl : ∀ t ∈ Icc p q, Function.invFunOn φ (Icc p q) (φ t) = t := fun t ht =>
    h.mono.injOn (hinv _ (h.maps ht)).1 ht (hinv _ (h.maps ht)).2
  have hs : StrictMonoOn (Function.invFunOn φ (Icc p q)) I := fun x hx y hy hxy =>
    (h.mono.lt_iff_lt (hinv x hx).1 (hinv y hy).1).1 (by rwa [(hinv x hx).2, (hinv y hy).2])
  refine ⟨_, ⟨hs.monotoneOn, fun u hu => (hinv u hu).1, fun t ht => ⟨φ t, h.maps ht, hl t ht⟩⟩, hs, hl, fun u hu => ?_⟩
  rw [← h.run _ (hinv u hu).1, (hinv u hu).2]

/-- **Two simple curves with one common end** are the parts of one simple curve. -/
theorem exists_join {c₁ c₂ : Curve} (h₁ : c₁.Simple) (h₂ : c₂.Simple) (e : c₂.finish = c₁.start) (hm : c₂.trace ∩ c₁.trace ⊆ {c₁.start}) :
    ∃ c σ, (∃ ρ, Rest c c₂ 0 σ ρ) ∧ (∃ ρ, Rest c c₁ σ 1 ρ) ∧ c.run σ = c₁.start ∧ c.Simple := by
  have e' : c₂.run 1 = c₁.run 0 := e
  set r : ℝ → Sph := fun t => if t ≤ 1 then c₂.run t else c₁.run (t - 1) with hr
  have hrc : Continuous r := Continuous.if_le (N17_2Window.continuous_run c₂) ((N17_2Window.continuous_run c₁).comp (continuous_id.sub continuous_const))
    continuous_id continuous_const fun t ht => by
      have ht : t = 1 := ht
      subst ht; show c₂.run 1 = c₁.run (1 - 1); rw [sub_self]; exact e'
  have r1 : ∀ t, t ≤ 1 → r t = c₂.run t := fun t ht => ite_eq_left ht
  have r2 : ∀ t, 1 ≤ t → r t = c₁.run (t - 1) := fun t ht => by
    rcases ht.eq_or_lt with rfl | h
    · rw [r1 1 le_rfl, sub_self]; exact e'
    · exact ite_eq_right (not_le.2 h)
  have key : ∀ x ∈ Icc (0:ℝ) 2, ∀ y ∈ Icc (0:ℝ) 2, x ≤ 1 → 1 ≤ y → r x = r y → x = y := fun x hx y hy h1 h2 h => by
    have hx' : x ∈ I := ⟨hx.1, h1⟩
    have hy' : y - 1 ∈ I := ⟨by linarith, by linarith [hy.2]⟩
    rw [r1 x h1, r2 y h2] at h
    have h3 : c₂.run x = c₁.run 0 := hm ⟨⟨x, hx', rfl⟩, ⟨y - 1, hy', h.symm⟩⟩
    have h4 : x = 1 := h₂ hx' ⟨zero_le_one, le_rfl⟩ (h3.trans e'.symm)
    have h5 : y - 1 = 0 := h₁ hy' ⟨le_rfl, zero_le_one⟩ (h.symm.trans h3)
    linarith
  have hri : InjOn r (Icc 0 2) := fun x hx y hy h => by
    rcases le_total x 1 with h1 | h1 <;> rcases le_total y 1 with h2 | h2
    · rw [r1 x h1, r1 y h2] at h; exact h₂ ⟨hx.1, h1⟩ ⟨hy.1, h2⟩ h
    · exact key x hx y hy h1 h2 h
    · exact (key y hy x hx h2 h1 h.symm).symm
    · rw [r2 x h1, r2 y h2] at h
      have := h₁ (show x - 1 ∈ I from ⟨by linarith, by linarith [hx.2]⟩) (show y - 1 ∈ I from ⟨by linarith, by linarith [hy.2]⟩) h
      linarith
  obtain ⟨c, ψ, P⟩ := exists_pm (by norm_num : (0:ℝ) < 2) hrc.continuousOn hri
  obtain ⟨τ, T1, T2, T3, T4⟩ := P.inv
  have m1 : (1:ℝ) ∈ Icc (0:ℝ) 2 := ⟨zero_le_one, one_le_two⟩
  have hσ := P.maps m1
  have hσ0 : 0 < ψ 1 := by rw [← P.zero]; exact P.mono P.mp m1 one_pos
  have hσ1 : ψ 1 < 1 := by
    have := P.mono m1 P.mq one_lt_two
    rwa [P.one] at this
  have t0 : τ 0 = 0 := T1.left zero_le_one
  have t1 : τ 1 = 2 := T1.right zero_le_one
  have tσ : τ (ψ 1) = 1 := T3 1 m1
  refine ⟨c, ψ 1, ⟨τ, hσ0, ⟨le_rfl, zero_le_one⟩, hσ, T1.cont.mono (Icc_subset_Icc_right hσ.2), T2.mono (Icc_subset_Icc_right hσ.2), t0, tσ,
    fun t ht => ?_⟩, ⟨fun t => τ t - 1, hσ1, hσ, ⟨zero_le_one, le_rfl⟩, (T1.cont.mono (Icc_subset_Icc_left hσ.1)).sub continuousOn_const,
    fun x hx y hy hxy => sub_lt_sub_right (T2 ⟨hσ.1.trans hx.1, hx.2⟩ ⟨hσ.1.trans hy.1, hy.2⟩ hxy) _, by simp only [tσ, sub_self], by simp only [t1]; norm_num,
    fun t ht => ?_⟩, ?_, P.simple hri⟩
  · have ht' : t ∈ I := ⟨ht.1, ht.2.trans hσ.2⟩
    rw [T4 t ht', r1 _ (by rw [← tσ]; exact T1.mono ht' hσ ht.2)]
  · have ht' : t ∈ I := ⟨hσ.1.trans ht.1, ht.2⟩
    rw [T4 t ht', r2 _ (by rw [← tσ]; exact T1.mono hσ ht' ht.1)]
  · rw [P.run 1 m1, r2 1 le_rfl, sub_self]; rfl

/-- **Two bands which meet at a cut.** -/
theorem exists_jn {Z₁ Z₂ : BankPair} {G₁ G₂ : Set Chamber} {X X₁ X₂ : Curve} {a : ℝ} {τ₁ τ₂ : ℝ → ℝ} (h1 : Pre Z₁ G₁ X₁) (h2 : Pre Z₂ G₂ X₂)
    (r1 : Rest X X₁ 0 a τ₁) (r2 : Rest X X₂ a 1 τ₂) (hc : Cut X.run a) (hm : Z₁.closed ∩ Z₂.closed ⊆ {X.run a}) :
    ∃ Z σ, Jn Z Z₁ Z₂ G₁ G₂ X X₁ X₂ a τ₁ τ₂ σ := by
  have hs : ∀ s, (Z₁ s).start = X.run a := fun s => by
    rw [(h1.walk s).2.1]; show X₁.run 1 = _; rw [← r1.one]; exact r1.run a ⟨r1.lt.le, le_rfl⟩
  have hf : ∀ s, (Z₂ s).finish = X.run a := fun s => by
    rw [(h2.walk s).2.2]; show X₂.run 0 = _; rw [← r2.zero]; exact r2.run a ⟨le_rfl, r2.lt.le⟩
  have hJ : ∀ s, ∃ c σ, (∃ ρ, Rest c (Z₂ s) 0 σ ρ) ∧ (∃ ρ, Rest c (Z₁ s) σ 1 ρ) ∧ c.run σ = (Z₁ s).start ∧ c.Simple := fun s =>
    exists_join (h1.walk s).1 (h2.walk s).1 ((hf s).trans (hs s).symm) fun w hw => by
      rw [hs s]; exact hm ⟨walk_closed s hw.2, walk_closed s hw.1⟩
  choose Z σ hR2 hR1 hσ hS using hJ
  have m1 : ∀ w ∈ X₁.trace, X.firstTime {w} ∈ Icc 0 a := fun w hw => by
    rw [r1.trace] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    have htI : t ∈ I := ⟨ht.1, ht.2.trans r1.hb.2⟩
    exact ⟨(N17_2Step.firstTime_spec (c := X) (z := X.run t) ⟨t, htI, rfl⟩).1.1, (N16_1Fin.firstTime_le htI rfl).trans ht.2⟩
  have m2 : ∀ w ∈ X₂.trace, X.firstTime {w} ∈ Icc a 1 := fun w hw => by
    rw [r2.trace] at hw
    obtain ⟨t, ht, rfl⟩ := hw
    have htI : t ∈ I := ⟨r2.ha.1.trans ht.1, ht.2⟩
    obtain ⟨b1, b2⟩ := N17_2Step.firstTime_spec (c := X) (z := X.run t) ⟨t, htI, rfl⟩
    refine ⟨not_lt.1 fun h => ?_, b1.2⟩
    exact h.ne (hc.2 _ ⟨b1.1, h.le⟩ t ht b2).1
  refine ⟨Z, σ, ⟨h1, ⟨r1, m1⟩, fun s => ?_⟩, ⟨h2, ⟨r2, m2⟩, fun s => ?_⟩, hc, fun s => (hσ s).trans (hs s), hm⟩
  · obtain ⟨ρ, h⟩ := hR1 s; exact ⟨ρ, pc_simple h (hS s)⟩
  · obtain ⟨ρ, h⟩ := hR2 s; exact ⟨ρ, pc_simple h (hS s)⟩

/-- The clock of the second part. -/
theorem Pm.part {X X₂ : Curve} {r : ℝ → Sph} {p p' q : ℝ} {χ τ : ℝ → ℝ} (h : Pm X r p q χ) (hp : p ≤ p') (hq : p' < q) (R : Rest X X₂ (χ p') 1 τ) :
    Pm X₂ r p' q (τ ∘ χ) := by
  have hs : Icc p' q ⊆ Icc p q := Icc_subset_Icc_left hp
  have m : ∀ t ∈ Icc p' q, χ t ∈ Icc (χ p') 1 := fun t ht =>
    ⟨h.mono.monotoneOn ⟨hp, hq.le⟩ (hs ht) ht.1, (h.maps (hs ht)).2⟩
  have hT : Mon τ (χ p') 1 0 1 := by
    have := Mon.of_cont R.mono.monotoneOn R.cont R.lt.le
    rwa [R.zero, R.one] at this
  refine ⟨hq, fun x hx y hy hxy => R.mono (m x hx) (m y hy) (h.mono (hs hx) (hs hy) hxy), fun t ht => hT.maps _ (m t ht), fun y hy => ?_, fun t ht => ?_⟩
  · obtain ⟨u, hu, rfl⟩ := hT.surj y hy
    obtain ⟨t, ht, rfl⟩ := h.surj ⟨(h.maps ⟨hp, hq.le⟩).1.trans hu.1, hu.2⟩
    exact ⟨t, ⟨(h.mono.le_iff_le ⟨hp, hq.le⟩ ht).1 hu.1, ht.2⟩, rfl⟩
  · exact (R.run _ (m t ht)).trans (h.run t (hs ht))

end IGBlueprint.Lib.N50_2Fin
