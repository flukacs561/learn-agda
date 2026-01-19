{-# OPTIONS --cubical --two-level --guardedness #-}

module CubicalTest where
    open import Cubical.Core.Primitives
    open import Cubical.Foundations.Prelude as Prelude

    postulate
        undefined : ∀ {ℓ} {A : Set ℓ} → A

    constPathLambda : (A : Set) → (a : A) → Path A a a
    constPathLambda A a i = a

    _ : {A : Set} {a : A} → a ≡ a
    _ = Prelude.refl

    invert : (A : Set) (a b : A) (p : a ≡ b) → b ≡ a
    invert A a b p = λ i → p (~ i)

    congruence : {A B : Set} → (f : A → B) → {a b : A} → (p : a ≡ b) → f a ≡ f b
    congruence f p = λ i → f (p i)

    -- f ≡ g is just Path (A → B) f g
    -- that is, π : I → (A → B) such that π i₀ = f and π i₁ = g
    -- and ∀ i : I we have π i : A → B function
    -- And now it makes sense…
    -- This is precisely the definition of homotopy between maps
    functionExtensionality : {A B : Set} → {f g : A → B} → (p : ∀ a → f a ≡ g a) → f ≡ g
    functionExtensionality p = λ i a → p a i

    -- a ≡ b ugyanaz, mint Path A a b ugyanaz, mint π : I → A, π i0 = a, π i1 = b
    -- (a ≡ b) ≡ (b ≡ a) ugyanaz, mint Path Set (a ≡ b) (b ≡ a) ugyanaz, mint
    -- ρ : I → (I → A) ahol ρ i0 = a ≡ b ás ρ i1 = b ≡ a.
    -- Ez nyilván igaz, de még nem tudjuk bebizonyítani...
    2ndOrderPath : {A : Set} → {a b : A} → (a ≡ b) ≡ (b ≡ a)
    2ndOrderPath = undefined


    
