::  +load of a state of version 0, as vere does it when the version of the
::  core changes (direct.c, _d_load): the cores are driven through their
::  arms by axis with raw Nock, as vere drives them, so the old state is
::  used as it is.  The old state comes from a dojo variable bound with the
::  previous library, before the upgrade:
::    =lon +ska!test-ska-lon
::  and after the upgrade:
::    +ska!test-load lon
::  The migrated core and a fresh core of the new version are poked with the
::  formulas the old state memoized (hits on migrated entries), then with a
::  new one, and their products and states are compared.
::
/+  nc=nock-compilation
/+  hoot-zpdt
/+  hoot-zpdt-fol
::
:-  %say  |=  [* [old=* ~] ~]
=/  subject  ..ride:hoot-zpdt
=/  ride=^
  =>  subject
  ;;  ^
  !=
  (ride %noun '42')
=/  scow=^
  =>  subject
  ;;  ^
  !=
  (scow %ud 5)
::  arm axes, as vere has them
::
=/  load-axe  4
=/  poke-axe  23
=/  pull  |=([cor=* axe=@] .*(cor [9 axe 0 1]))
=/  at  |=([n=* axe=@] .*(n [0 axe]))
=/  poke
  |=  [cor=* ovo=*]
  ^-  [pro=* cor=*]
  =/  res  (slum (pull cor poke-axe) ovo)
  ?>  ?=(^ res)
  res
::  the state of a core, where +load reads it
::
=/  state  |=(cor=* (at cor 14))
::  the old core, of version 0: nothing but its state matters to +load
::
=/  old-core=*  [0 0 [%0 old ~ ~ ~ ~] 0]
=/  migrated=*
  ~>  %bout.[0 leaf+"load"]
  (slum (pull nc load-axe) old-core)
=/  fresh=*  nc
=^  pro=*  fresh  (poke fresh [%full ~ hoot-zpdt-fol])
=^  pro=*  fresh
  ~>  %bout.[0 leaf+"fresh ride poke"]
  (poke fresh [%full subject ride])
::  memoized in both: the old state analyzed these, the fresh core just did
::
=^  pro-m-ride=*  migrated
  ~>  %bout.[0 leaf+"migrated ride poke (memo hits)"]
  (poke migrated [%full subject ride])
=^  pro-f-ride=*  fresh
  ~>  %bout.[0 leaf+"fresh ride poke again (memo hits)"]
  (poke fresh [%full subject ride])
::  new to both
::
=^  pro-m-scow=*  migrated
  ~>  %bout.[0 leaf+"migrated scow poke"]
  (poke migrated [%full subject scow])
=^  pro-f-scow=*  fresh
  ~>  %bout.[0 leaf+"fresh scow poke"]
  (poke fresh [%full subject scow])
::  state: [version long-ska jets-hot cache]
::  long-ska: [jets memo code fols calls]
::
=/  st-m  (state migrated)
=/  st-f  (state fresh)
=/  lon-m  (at st-m 6)
=/  lon-f  (at st-f 6)
:-  %noun
:*  version+(at st-m 2)
    same-ride-ir+=(pro-m-ride pro-f-ride)
    same-scow-ir+=(pro-m-scow pro-f-scow)
    same-long-ska+=(lon-m lon-f)
    same-jets+=((at lon-m 2) (at lon-f 2))
    same-memo+=((at lon-m 6) (at lon-f 6))
    same-code+=((at lon-m 14) (at lon-f 14))
    same-fols+=((at lon-m 30) (at lon-f 30))
    same-calls+=((at lon-m 31) (at lon-f 31))
    same-jets-hot+=((at st-m 14) (at st-f 14))
    same-cache+=((at st-m 15) (at st-f 15))
    %test-load-done
==
