import IGBlueprint.Lib.N29_13FinPhs

/-!
# Node 29.13: ordinary rays along a flow path

`Fw`: a ray of a label follows the path freshly. `exists_fw`: there is one at every time and for every label on which the path
lies. `exists_phase`: along a loop all of them have one and the same phase.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real

namespace IGBlueprint.Lib.N29_13Fin

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
  IGBlueprint.Lib.N29_12Fin

variable {p : Seed} {hk : flowing p.q} {hG : PlaneGraph (sd p.q)} {F : WPField (sd p.q).r → PlaneRay}
  {φ : ℝ} {w : ℂ} {H : PlaneField} {s : Finset Lab} {f : ∀ L : Lab, Fld (wd L)} {δ : Lab → ℕ → Ray}
  {z : ℝ → ℂ} {L L' : Lab} {n n' : ℕ} {t t' v v' a b : ℝ} {ℓ : ℝ × ℝ → ℂ}

/-- The point `x` of the log plane is on the sheet of the label. -/
def On (L : Lab) (x : ℂ) : Prop := Complex.exp x ∈ points L.win ∧ L.sh.log (Complex.exp x) = x

theorem on_near {U : Window} (hL : L.ok U) (hz : ContinuousAt z t) (h : On L (z t)) : ∀ᶠ r in 𝓝 t, On L (z r) := by
  have o := hL.over
  have hc : ContinuousAt (fun r => Complex.exp (z r)) t := Complex.continuous_exp.continuousAt.comp hz
  have hlc : ContinuousAt (fun r => L.sh.log (Complex.exp (z r))) t :=
    (o.1.continuousOn.continuousAt (L.win.isOpen.mem_nhds h.1)).comp (f := fun r => Complex.exp (z r)) hc
  have hb : ball (z t) 1 ∈ 𝓝 (L.sh.log (Complex.exp (z t))) := by rw [h.2]; exact ball_mem_nhds _ one_pos
  filter_upwards [hc.eventually (L.win.isOpen.mem_nhds h.1), hz.eventually (ball_mem_nhds _ one_pos),
    hlc.eventually hb] with r h1 h2 h3
  refine ⟨h1, N29_1.exp_injOn_ball (z t) h3 h2 ?_⟩
  rw [o.2 _ h1]; exact sub_zero _

/-- The ray number `n` of the label follows `exp ∘ z` freshly. -/
structure Fw (k φ : ℝ) (δ : Lab → ℕ → Ray) (z : ℝ → ℂ) (L : Lab) (n : ℕ) (t v : ℝ) : Prop where
  seed : rs n ∈ points (wd L)
  fresh : (cp k φ L n (δ L n)).fresh v
  germ : Germ (ex z) (cp k φ L n (δ L n)).pos t v

theorem exists_fw (hF : Fam hk hG φ H s f δ) (hL : L ∈ s) (hok : L.ok ⊤) {g : PlaneField}
    (hg : Gd hk hG F φ w g) (hfit : Fits p.q p H L g) (hu : Fl hk hG F φ w p H z t) (ho : On L (z t)) :
    ∃ n v, Fw p.q φ δ z L n t v := by
  set x := Complex.exp (z t) with hxd
  obtain ⟨ε, hε, hεL⟩ := Metric.isOpen_iff.1 L.win.isOpen x ho.1
  obtain ⟨j, v, v', hv, hFr, hgm, hpast⟩ := hu.chart hok hg hfit ho.1 ho.2 (half_pos hε)
  have hcl : closure (Metric.ball x (ε / 2)) ⊆ points L.win :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hεL)
  have hrd := hg.rd (j + 1)
  have hz : rs j ∈ points L.win := hcl (seed_mem (hrd.ridge) (t := v') hpast)
  have hN : fieldCongr (sd p.q).r (restrictField L.win (f L)) (restrictField L.win g) := by
    rw [hF.field L hL]; exact hfit
  have hz' : rs j ∈ points (wd L) := win_le hok hz
  have hpd := hF.pd L hL j hz'
  obtain ⟨T, T', hvT, hTa, e, he⟩ := start_plane hpd hrd (win_le hok) hN hz (v := v) fun q hq =>
    hεL (Metric.ball_subset_ball (by linarith) (hpast q (hq.trans hv.le)))
  have hcI : ∀ q ≤ T', q ∈ (cp p.q φ L j (δ L j)).I := fun q hq => low_alive hTa hq
  have he2 : ∀ r : Iic T, (cp p.q φ L j (δ L j)).pos (e r) = ln F φ (rs j) g r := fun r => by
    rw [← he r]; exact hpd.fine.pos_eq (hcI _ (e r).2)
  exact ⟨j, ((e ⟨v, hvT.le⟩ : Iic T') : ℝ), hz', fresh_of_fr hpd.fine.isPath (hcI _ (e ⟨v, hvT.le⟩).2)
    (Fr.iso e he2 ⟨v, hvT.le⟩ hFr), hgm.trans (germ_of_iso e he2 ⟨v, hvT.le⟩ hvT)⟩

/-- The exact rule between two such rays. -/
theorem fw_rule (hF : Fam hk hG φ H s f δ) (hL : L ∈ s) (hL' : L' ∈ s) (h : Fw p.q φ δ z L n t v)
    (h' : Fw p.q φ δ z L' n' t' v') (he : z t = z t') (ho : On L (z t)) (ho' : On L' (z t)) :
    ∃ (O : Window) (T : Fld O), LocalRule p.q (fun _ => univ) T (cp p.q φ L n (δ L n))
        (cp p.q φ L' n' (δ L' n')) v v' := by
  have e1 : (cp p.q φ L n (δ L n)).pos v = Complex.exp (z t) := h.germ.pos
  have e2 : (cp p.q φ L' n' (δ L' n')).pos v' = Complex.exp (z t') := h'.germ.pos
  refine hF.rule L hL L' hL' n n' h.seed h'.seed v v' ⟨h.fresh, h'.fresh, ?_⟩ ?_ ?_ ?_
  · rw [e1, e2, he]
  · rw [e1]; exact ho.1
  · rw [e1]; exact ho'.1
  · rw [e1, ho.2, ho'.2]

theorem fw_isPath (hF : Fam hk hG φ H s f δ) (hL : L ∈ s) (h : Fw p.q φ δ z L n t v) :
    IsPath (cp p.q φ L n (δ L n)) := (hF.pd L hL n h.seed).fine.isPath

theorem fw_ph_unique (hF : Fam hk hG φ H s f δ) (hL : L ∈ s) (hL' : L' ∈ s) (hab : a < b)
    (ht : t ∈ Icc a b) (h : Fw p.q φ δ z L n t v) (h' : Fw p.q φ δ z L' n' t v') (ho : On L (z t))
    (ho' : On L' (z t)) {N N' : ℤ} (hN : Ph z ℓ a b (cp p.q φ L n (δ L n)) t v N)
    (hN' : Ph z ℓ a b (cp p.q φ L' n' (δ L' n')) t v' N') : N = N' := by
  obtain ⟨O, T, hr⟩ := fw_rule hF hL hL' h h' rfl ho ho'
  have hin : (cp p.q φ L n (δ L n)).sameIn (cp p.q φ L' n' (δ L' n')) v v' :=
    (sameIn_iff (fw_isPath hF hL h) (fw_isPath hF hL' h') h.fresh.2.1.1 h'.fresh.2.1.1).2
      ((Germ.symm h.germ).trans h'.germ).co_neg
  obtain ⟨h1, h2⟩ := hr.1 hin
  exact ph_unique (chi_pos' hk).ne' hab ht hN hN' rfl h1 h2

/-- **One phase along the loop.** -/
theorem exists_phase (hF : Fam hk hG φ H s f δ) (hs : ∀ L ∈ s, L.ok ⊤) (hab : a < b) (hz : Continuous z)
    (hℓ : ContinuousOn ℓ (Dom a b)) (heℓ : ∀ q ∈ Dom a b, Complex.exp (ℓ q) = z q.2 - z q.1)
    (hex : ∀ t ∈ Icc a b, ∃ L ∈ s, On L (z t) ∧ ∃ n v, Fw p.q φ δ z L n t v) :
    ∃ N : ℤ, ∀ t ∈ Icc a b, ∃ L ∈ s, On L (z t) ∧ ∃ n v, Fw p.q φ δ z L n t v ∧
      Ph z ℓ a b (cp p.q φ L n (δ L n)) t v N := by
  have h1 : ∀ t : ℝ, ∃ N : ℤ, t ∈ Icc a b → ∃ L ∈ s, On L (z t) ∧ ∃ n v, Fw p.q φ δ z L n t v ∧
      Ph z ℓ a b (cp p.q φ L n (δ L n)) t v N := fun t => by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨L, hL, ho, n, v, h⟩ := hex t ht
      obtain ⟨N, hN⟩ := exists_ph hab hz.continuousAt hz.continuousOn ht hℓ heℓ h.fresh.1 h.germ
      exact ⟨N, fun _ => ⟨L, hL, ho, n, v, h, hN⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose N hN using h1
  have hc : ContinuousOn N (Icc a b) := fun t ht => by
    obtain ⟨L, hL, ho, n, v, h, hP⟩ := hN t ht
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (on_near (hs L hL) hz.continuousAt ho),
      mem_nhdsWithin_of_mem_nhds (hP.near (fresh_near (fw_isPath hF hL h) h.fresh))] with r hr h2 ⟨v', h3, h4⟩
    obtain ⟨L', hL', ho', n', v'', h', hP'⟩ := hN r hr
    exact (fw_ph_unique hF hL hL' hab hr ⟨h.seed, h3, h4.germ⟩ h' h2 ho' h4 hP').symm
  refine ⟨N a, fun t ht => ?_⟩
  rw [isPreconnected_Icc.constant hc ⟨le_rfl, hab.le⟩ ht]
  exact hN t ht

/-- A finite set of labels along a compact piece of a path. -/
theorem exists_labels (hz : Continuous z) (hfl : ∀ t, Fl hk hG F φ w p H z t) (a b : ℝ) :
    ∃ s : Finset Lab, (∀ L ∈ s, L.ok ⊤) ∧ ∀ t ∈ Icc a b, ∃ L ∈ s, On L (z t) := by
  classical
  have h1 : ∀ t, ∃ L : Lab, L.ok ⊤ ∧ On L (z t) := fun t => by
    obtain ⟨L, g, -, -, -, hL, -, -, hx, hlog, -⟩ := hfl t
    exact ⟨L, hL, hx, hlog⟩
  choose lb hl1 hl2 using h1
  obtain ⟨T, -, hT⟩ := isCompact_Icc.elim_nhds_subcover (s := Icc a b) (fun t => {r | On (lb t) (z r)})
    fun t _ => on_near (hl1 t) hz.continuousAt (hl2 t)
  refine ⟨T.image lb, fun L hL => ?_, fun t ht => ?_⟩
  · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hL
    exact hl1 t
  · obtain ⟨r, hr, h2⟩ := mem_iUnion₂.1 (hT ht)
    exact ⟨lb r, Finset.mem_image_of_mem _ hr, h2⟩

end IGBlueprint.Lib.N29_13Fin
