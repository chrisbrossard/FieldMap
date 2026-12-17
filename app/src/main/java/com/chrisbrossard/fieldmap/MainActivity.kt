package com.chrisbrossard.fieldmap

import java.util.Locale
import org.maplibre.android.style.expressions.Expression.*
import org.maplibre.android.style.layers.PropertyFactory.*
import android.util.JsonWriter
import android.graphics.BitmapFactory
import android.graphics.Color
import android.os.Bundle
import androidx.activity.ComponentActivity
import androidx.lifecycle.lifecycleScope
import kotlinx.coroutines.Dispatchers
import kotlinx.coroutines.launch
import kotlinx.coroutines.withContext
import org.maplibre.android.MapLibre
import org.maplibre.android.camera.CameraPosition
import org.maplibre.android.geometry.LatLng
import org.maplibre.android.maps.MapView
import org.maplibre.android.maps.Style
import org.maplibre.android.style.expressions.Expression.color
import org.maplibre.android.style.expressions.Expression.concat
import org.maplibre.android.style.expressions.Expression.eq
import org.maplibre.android.style.expressions.Expression.get
import org.maplibre.android.style.expressions.Expression.literal
import org.maplibre.android.style.expressions.Expression.switchCase
import org.maplibre.android.style.expressions.Expression.toString
import org.maplibre.android.style.layers.HillshadeLayer
import org.maplibre.android.style.layers.LineLayer
import org.maplibre.android.style.layers.PropertyFactory.hillshadeExaggeration
import org.maplibre.android.style.layers.PropertyFactory.lineColor
import org.maplibre.android.style.layers.PropertyFactory.lineOpacity
import org.maplibre.android.style.layers.PropertyFactory.lineWidth
import org.maplibre.android.style.layers.PropertyFactory.symbolPlacement
import org.maplibre.android.style.layers.PropertyFactory.textColor
import org.maplibre.android.style.layers.PropertyFactory.textField
import org.maplibre.android.style.layers.PropertyFactory.textHaloColor
import org.maplibre.android.style.layers.PropertyFactory.textHaloWidth
import org.maplibre.android.style.layers.PropertyFactory.textSize
import org.maplibre.android.style.layers.SymbolLayer
import org.maplibre.android.style.sources.GeoJsonSource
import org.maplibre.android.style.sources.RasterDemSource
import org.maplibre.android.style.sources.TileSet
import org.maplibre.geojson.Feature
import org.maplibre.geojson.FeatureCollection
import org.maplibre.geojson.LineString
import org.maplibre.geojson.Point
import java.io.File
import java.io.FileOutputStream
import java.io.IOException
import java.net.URL
import android.widget.Toast
import android.location.GnssStatus
import android.location.Location
import android.location.LocationListener
import android.location.LocationManager
import android.os.Handler
import android.os.Looper
import org.maplibre.android.location.engine.LocationEngineRequest
import kotlin.math.PI
import kotlin.math.abs
import kotlin.math.atan
import kotlin.math.ceil
import kotlin.math.cos
import kotlin.math.floor
import kotlin.math.ln
import kotlin.math.sinh
import kotlin.math.tan

import android.Manifest
import android.annotation.SuppressLint
import android.content.pm.PackageManager
import android.widget.Button
import androidx.activity.result.contract.ActivityResultContracts
import androidx.core.content.ContextCompat
import com.google.android.gms.location.LocationServices
import com.google.android.gms.location.Priority
import com.google.android.gms.tasks.CancellationTokenSource
import org.maplibre.android.style.layers.PropertyFactory.textFont

import org.maplibre.android.location.LocationComponentActivationOptions
import org.maplibre.android.location.modes.CameraMode
import org.maplibre.android.location.modes.RenderMode
import org.maplibre.android.maps.MapLibreMap

import android.view.Gravity
import android.widget.FrameLayout

import org.maplibre.geojson.MultiLineString

import com.google.android.material.snackbar.Snackbar
import android.app.AlertDialog
import android.content.Context
import android.content.Intent
import android.graphics.Typeface
import android.hardware.Sensor
import android.hardware.SensorEvent
import android.hardware.SensorEventListener
import android.hardware.SensorManager
import android.net.Uri
import android.provider.Settings
import android.view.View
import android.widget.EditText
import android.widget.TextView
import androidx.core.content.edit
import androidx.core.graphics.toColorInt
import org.maplibre.android.camera.CameraUpdateFactory
import org.maplibre.android.plugins.scalebar.ScaleBarOptions
import org.maplibre.android.plugins.scalebar.ScaleBarPlugin
import org.maplibre.android.style.layers.PropertyFactory.lineDasharray
import android.graphics.PointF
import android.view.HapticFeedbackConstants
import android.view.MotionEvent
import androidx.core.content.FileProvider
import androidx.core.graphics.createBitmap

class MainActivity : ComponentActivity(), SensorEventListener {

     private lateinit var loadedStyle: Style

    val rotationMatrix = FloatArray(9)
    val inclinationMatrix = FloatArray(9)
    val orientation = FloatArray(3)
    val gravity = FloatArray(3)
    val geomagnetic = FloatArray(3)

    private lateinit var mapLibreMap: MapLibreMap

    private lateinit var sensorManager: SensorManager
    private lateinit var accelerometer: Sensor
    private lateinit var magnetometer: Sensor

    private var compassMode = false

    private val accelXHistory = ArrayDeque<Float>()
    private val accelYHistory = ArrayDeque<Float>()
    private val accelZHistory = ArrayDeque<Float>()

    private val magnetXHistory = ArrayDeque<Float>()
    private val magnetYHistory = ArrayDeque<Float>()
    private val magnetZHistory = ArrayDeque<Float>()

    private val HISTORY_SIZE = 20

    private val waypointFeatures = mutableListOf<Feature>()
    private var selectedWaypoint: Feature? = null
    private var draggingWaypointId: String? = null
    private lateinit var waypointTooltip: TextView
    private lateinit var mapView: MapView

    val styleUrl = "https://" + "tiles.openfreemap.org/styles/liberty"

    private lateinit var downloadButton: Button

    private lateinit var locationButton: Button

    private val nativeGpsListener = object : LocationListener {
        override fun onLocationChanged(location: Location) {
            if (::mapLibreMap.isInitialized) {
                if (mapLibreMap.locationComponent.isLocationComponentActivated && mapLibreMap.locationComponent.isLocationComponentEnabled) {
                    mapLibreMap.locationComponent.forceLocationUpdate(location)
                }
            }
        }
        @Deprecated("Deprecated in API 29")
        override fun onStatusChanged(provider: String?, status: Int, extras: Bundle?) {}
        override fun onProviderEnabled(provider: String) {}
        override fun onProviderDisabled(provider: String) {}
    }

    private lateinit var gpsStatusPill: TextView
    private var isGnssCallbackRegistered = false

    private enum class GpsStatusState {
        OFF, SEARCHING, LOCKED
    }

    private val gnssStatusCallback = object : GnssStatus.Callback() {
        override fun onStarted() {
            super.onStarted()
            runOnUiThread {
                updateGpsPill(GpsStatusState.SEARCHING, 0)
            }
        }

        override fun onStopped() {
            super.onStopped()
            runOnUiThread {
                updateGpsPill(GpsStatusState.OFF, 0)
            }
        }

        override fun onFirstFix(ttffMillis: Int) {
            super.onFirstFix(ttffMillis)
        }

        override fun onSatelliteStatusChanged(status: GnssStatus) {
            super.onSatelliteStatusChanged(status)
            var usedCount = 0
            val count = status.satelliteCount
            for (i in 0 until count) {
                if (status.usedInFix(i)) {
                    usedCount++
                }
            }
            runOnUiThread {
                if (usedCount > 0) {
                    updateGpsPill(GpsStatusState.LOCKED, usedCount)
                } else {
                    updateGpsPill(GpsStatusState.SEARCHING, 0)
                }
            }
        }
    }

    private fun updateGpsPill(state: GpsStatusState, satCount: Int) {
        if (!::gpsStatusPill.isInitialized) return
        when (state) {
            GpsStatusState.OFF -> {
                gpsStatusPill.text = "⚪ GPS: Off"
                gpsStatusPill.setTextColor("#9CA3AF".toColorInt())
            }
            GpsStatusState.SEARCHING -> {
                gpsStatusPill.text = "🟡 GPS: Searching"
                gpsStatusPill.setTextColor("#F59E0B".toColorInt())
            }
            GpsStatusState.LOCKED -> {
                gpsStatusPill.text = "🟢 GPS: Locked ($satCount sats)"
                gpsStatusPill.setTextColor("#10B981".toColorInt())
            }
        }
    }

    @SuppressLint("MissingPermission")
    private fun registerGnssCallback() {
        if (isGnssCallbackRegistered) return

        val hasFinePermission = ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED

        if (!hasFinePermission) return

        val locationManager = getSystemService(Context.LOCATION_SERVICE) as? LocationManager ?: return
        try {
            val registered = locationManager.registerGnssStatusCallback(
                gnssStatusCallback,
                Handler(Looper.getMainLooper())
            )
            if (registered) {
                isGnssCallbackRegistered = true
                if (locationManager.isProviderEnabled(LocationManager.GPS_PROVIDER)) {
                    updateGpsPill(GpsStatusState.SEARCHING, 0)
                } else {
                    updateGpsPill(GpsStatusState.OFF, 0)
                }
            }
        } catch (e: Exception) {
            android.util.Log.e("GnssStatus", "Failed to register GNSS callback", e)
        }
    }

    private fun unregisterGnssCallback() {
        if (!isGnssCallbackRegistered) return
        val locationManager = getSystemService(Context.LOCATION_SERVICE) as? LocationManager
        try {
            locationManager?.unregisterGnssStatusCallback(gnssStatusCallback)
        } catch (e: Exception) {
            android.util.Log.e("GnssStatus", "Failed to unregister GNSS callback", e)
        } finally {
            isGnssCallbackRegistered = false
            updateGpsPill(GpsStatusState.OFF, 0)
        }
    }

    private var isMapInitialized = false

    private val locationPermissionLauncher = registerForActivityResult(
        ActivityResultContracts.RequestMultiplePermissions()
    ) { _ -> // permissions not reliable
        val finePermGranted = ContextCompat.checkSelfPermission(
            this@MainActivity,
            Manifest.permission.ACCESS_FINE_LOCATION
        ) ==
                PackageManager.PERMISSION_GRANTED
        val coarsePermGranted = ContextCompat.checkSelfPermission(
            this@MainActivity,
            Manifest.permission.ACCESS_COARSE_LOCATION
        ) ==
                PackageManager.PERMISSION_GRANTED
        if (finePermGranted || coarsePermGranted) {
            mapView.getMapAsync { map ->
                enableLocationComponent(map, loadedStyle)
            }
            moveToCurrentLocation()
            registerGnssCallback()
        } else {
            AlertDialog.Builder(this)
                .setTitle("Location Permission Required")
                .setMessage(
                    "Field Map needs location permission " +
                            "to show your position on the map."
                )
                .setPositiveButton("Retry") { _, _ ->
                    mapView.getMapAsync { map ->
                        enableLocationComponent(map, loadedStyle)
                    }
                    moveToCurrentLocation()
                }
                .setNegativeButton("Settings") { _, _ ->
                    val intent = Intent(
                        Settings.ACTION_APPLICATION_DETAILS_SETTINGS,
                        Uri.fromParts("package", packageName, null)
                    )
                    startActivity(intent)
                }
                .show()
        }
    }

    private val fusedLocationClient by lazy {
        LocationServices.getFusedLocationProviderClient(this)
    }

    private val boxSizeKm = 15.0

    private val zoomLevel = 12

    override fun onCreate(savedInstanceState: Bundle?) {
        super.onCreate(savedInstanceState)

        sensorManager = getSystemService(Context.SENSOR_SERVICE) as SensorManager

        accelerometer = sensorManager.getDefaultSensor(Sensor.TYPE_ACCELEROMETER)!!
        magnetometer = sensorManager.getDefaultSensor(Sensor.TYPE_MAGNETIC_FIELD)!!

        MapLibre.getInstance(this)
        mapView = MapView(this)
        mapView.onCreate(savedInstanceState)

        val rootLayout = FrameLayout(this)
        rootLayout.addView(mapView)

        gpsStatusPill = TextView(this).apply {
            text = "⚪ GPS: Off"
            setTextColor("#9CA3AF".toColorInt())
            textSize = 12f
            typeface = Typeface.DEFAULT_BOLD
            setPadding(
                (12 * resources.displayMetrics.density).toInt(),
                (6 * resources.displayMetrics.density).toInt(),
                (12 * resources.displayMetrics.density).toInt(),
                (6 * resources.displayMetrics.density).toInt()
            )
            background = android.graphics.drawable.GradientDrawable().apply {
                setColor("#D91E293B".toColorInt())
                cornerRadius = 16 * resources.displayMetrics.density
            }
        }
        val pillParams = FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.WRAP_CONTENT,
            FrameLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            gravity = Gravity.TOP or Gravity.START
            setMargins(
                (16 * resources.displayMetrics.density).toInt(),
                (8 * resources.displayMetrics.density).toInt(),
                0,
                0
            )
        }
        rootLayout.addView(gpsStatusPill, pillParams)

        val exportGpxButton = Button(this).apply {
            text = "Export GPX" //context.getString(R.string.export_gpx)
            setOnClickListener {
                exportWaypointsToGpx()
            }
        }
        styleFloatingButton(exportGpxButton)
        val exportGpxButtonParams = FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.WRAP_CONTENT,
            FrameLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            gravity = Gravity.BOTTOM or Gravity.END
            setMargins(0, 0, 48, 534) // Stacked cleanly above compassButton
        }
        rootLayout.addView(exportGpxButton, exportGpxButtonParams)

        val compassButton = Button(this).apply {
            text = getString(R.string.compass)
            setOnClickListener {
                compassMode = !compassMode
                if (compassMode) {
                    sensorManager.registerListener(
                        this@MainActivity,
                        accelerometer,
                        SensorManager.SENSOR_DELAY_UI
                    )
                    sensorManager.registerListener(
                        this@MainActivity,
                        magnetometer,
                        SensorManager.SENSOR_DELAY_UI
                    )
                } else {
                    sensorManager.unregisterListener(this@MainActivity)
                    val position = CameraPosition.Builder(mapLibreMap.cameraPosition)
                        .bearing(0.0)
                        .build()

                    mapLibreMap.animateCamera(
                        CameraUpdateFactory.newCameraPosition(position),
                        400
                    )
                }
            }
        }
        styleFloatingButton(compassButton)
        val compassButtonParams = FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.WRAP_CONTENT,
            FrameLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            gravity = Gravity.BOTTOM or Gravity.END
            setMargins(0, 0, 48, 372) // Stacked cleanly above CACHE THIS AREA
        }
        rootLayout.addView(compassButton, compassButtonParams)

        locationButton = Button(this).apply {
            text = "⌖"
            //textSize = 48f
            //setBackgroundColor(Color.TRANSPARENT)

            setOnClickListener {
                moveToCurrentLocation()
            }
        }
        styleFloatingButton(locationButton)
        val locButtonParams = FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.WRAP_CONTENT,
            FrameLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            gravity = Gravity.BOTTOM or Gravity.END
            setMargins(0, 0, 48, 210) // Stacked cleanly above CACHE THIS AREA
        }
        rootLayout.addView(locationButton, locButtonParams)

        downloadButton = Button(this).apply {
            text = context.getString(R.string.download_terrain)
            setOnClickListener {
                val btn = this
                mapView.getMapAsync { map ->
                    map.uiSettings.isTiltGesturesEnabled = true
                    val target = map.cameraPosition.target ?: return@getMapAsync
                    val currentStyle = map.style ?: return@getMapAsync

                    btn.isEnabled = false
                    btn.text = context.getString(R.string.downloading)

                    lifecycleScope.launch {
                        try {
                            val contours = withContext(Dispatchers.IO) {
                                downloadTerrainAndBuildContours(
                                    target.latitude,
                                    target.longitude
                                )
                            }
                            val contourFile = getContourFile(target.latitude, target.longitude)
                            getSharedPreferences("terrain_prefs", MODE_PRIVATE).edit {
                                putString("last_contour_file", contourFile.name)
                                    .putFloat("last_lat", target.latitude.toFloat())
                                    .putFloat("last_lon", target.longitude.toFloat())
                                }

                            addTerrainAndContoursToMap(
                                currentStyle,
                                getContourFile(
                                    target.latitude,
                                    target.longitude
                                )
                            ) //target.latitude, target.longitude) //contours) //target.latitude, target.longitude)
                            btn.text = context.getString(R.string.downloaded)
                        } catch (e: Exception) {
                            btn.text = context.getString(R.string.retry)
                        } finally {
                            btn.isEnabled = true
                        }
                    }
                }
            }
        }
        styleFloatingButton(downloadButton)
        val icon = ContextCompat.getDrawable(this, android.R.drawable.stat_sys_download)?.apply {
            setTint("#1F2937".toColorInt())
        }
        downloadButton.setCompoundDrawablesWithIntrinsicBounds(icon, null, null, null)
        downloadButton.compoundDrawablePadding = (8 * resources.displayMetrics.density).toInt()
        val params = FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.WRAP_CONTENT,
            FrameLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            gravity = Gravity.BOTTOM or Gravity.END
            setMargins(0, 0, 48, 48) // Bottom-right padding
        }

        rootLayout.addView(downloadButton, params)

        waypointTooltip = TextView(this).apply {
            visibility = View.GONE
            setTextColor("#1F2937".toColorInt())
            textSize = 13f
            typeface = Typeface.DEFAULT_BOLD
            val density = resources.displayMetrics.density
            setPadding((14 * density).toInt(), (8 * density).toInt(), (14 * density).toInt(), (8 * density).toInt())
            elevation = 8f * density
            background = android.graphics.drawable.GradientDrawable().apply {
                cornerRadius = 16f * density
                setColor(Color.WHITE)
                setStroke((1 * density).toInt(), "#D1D5DB".toColorInt())
            }
        }
        waypointTooltip.setOnClickListener {
            val targetFeature = selectedWaypoint ?: return@setOnClickListener
            val currentTitle = targetFeature.getStringProperty("title") ?: ""

            val input = EditText(this).apply {
                setText(currentTitle)
                setSelection(text.length)
                hint = "Waypoint name"
                isSingleLine = true
            }
            val container = FrameLayout(this).apply {
                val density = resources.displayMetrics.density
                setPadding((20 * density).toInt(), (8 * density).toInt(), (20 * density).toInt(), 0)
                addView(input)
            }

            AlertDialog.Builder(this)
                .setTitle("Edit Waypoint")
                .setView(container)
                .setPositiveButton("Save") { _, _ ->
                    val newTitle = input.text.toString().trim()
                    if (newTitle.isNotEmpty()) {
                        val targetId = targetFeature.getStringProperty("id")
                        val index = waypointFeatures.indexOfFirst {
                            it.getStringProperty("id") == targetId
                        }
                        if (index != -1) {
                            waypointFeatures[index].addStringProperty("title", newTitle)
                            saveWaypoints()
                            if (::mapLibreMap.isInitialized) {
                                mapLibreMap.getStyle { style ->
                                    refreshWaypointLayers(style)
                                }
                                showTooltip(mapLibreMap, waypointFeatures[index])
                            }
                        }
                    }
                }
                .setNeutralButton("Delete") { _, _ ->
                    deleteWaypoint(targetFeature)
                }
                .setNegativeButton("Cancel", null)
                .show()
        }
        rootLayout.addView(waypointTooltip, FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.WRAP_CONTENT,
            FrameLayout.LayoutParams.WRAP_CONTENT
        ))

        setContentView(rootLayout)

        //initMap()
        mapView.getMapAsync { map ->
            map.uiSettings.isTiltGesturesEnabled = true
            val styleBuilder = Style.Builder().fromUri(styleUrl)
            map.setStyle(styleBuilder) { style ->
                loadedStyle = style
                mapLibreMap = map
                setupWaypoints(map, style)

                val density = resources.displayMetrics.density
                val scaleBarPlugin = ScaleBarPlugin(mapView, map)
                val scaleBarOptions = ScaleBarOptions(this).apply {
                    //setTextColor(R.color.scale_bar_text)
                    setTextSize(12f * density)
                    setBarHeight(4f * density)
                    setBorderWidth(1.5f * density)
                    setRefreshInterval(15)
                    setMarginTop(40f * density)
                    setMarginLeft(16f * density)
                    //setMetricTable(true) // Meters and kilometers
                }
                scaleBarPlugin.create(scaleBarOptions)

                val prefs = getSharedPreferences("terrain_prefs", MODE_PRIVATE)
                val savedFileName = prefs.getString("last_contour_file", null)
                val savedFile = savedFileName?.let { File(File(filesDir, "contours"), it) }

                if (savedFile != null && savedFile.exists()) {
                    val savedLat = prefs.getFloat("last_lat", 0f).toDouble()
                    val savedLon = prefs.getFloat("last_lon", 0f).toDouble()

                    map.cameraPosition = CameraPosition.Builder()
                        .target(LatLng(savedLat, savedLon))
                        .zoom(13.0)
                        .build()

                    addTerrainAndContoursToMap(style, savedFile)
                } else {
                    map.cameraPosition = CameraPosition.Builder()
                        .target(LatLng(0.0, 0.0))
                        .zoom(1.0)
                        .build()
                }

                enableLocationComponent(map, style)
            }
        }
    }

    override fun onStart() {
        super.onStart()
        mapView.onStart()
        registerGnssCallback()
    }

    override fun onResume() {
        super.onResume()
        mapView.onResume()
        if (compassMode) {
            sensorManager.registerListener(
                this@MainActivity,
                accelerometer,
                SensorManager.SENSOR_DELAY_UI
            )
            sensorManager.registerListener(
                this@MainActivity,
                magnetometer,
                SensorManager.SENSOR_DELAY_UI
            )
        }
        startGpsUpdates()
        registerGnssCallback()
    }

    override fun onPause() {
        super.onPause()
        mapView.onPause()
        sensorManager.unregisterListener(this@MainActivity)
        stopGpsUpdates()
        unregisterGnssCallback()
    }

    override fun onStop() {
        super.onStop()
        stopGpsUpdates()
        unregisterGnssCallback()
        mapView.onStop()
    }

    @SuppressLint("MissingPermission")
    private fun startGpsUpdates() {
        val hasPermission = ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED || ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_COARSE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED

        if (!hasPermission) return

        val locationManager = getSystemService(Context.LOCATION_SERVICE) as? LocationManager ?: return
        val hasFine = ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED

        val minTimeMs = 10000L
        val minDistanceM = 5f

        try {
            locationManager.removeUpdates(nativeGpsListener)

            if (hasFine && locationManager.isProviderEnabled(LocationManager.GPS_PROVIDER)) {
                val lastGps = locationManager.getLastKnownLocation(LocationManager.GPS_PROVIDER)
                if (lastGps != null && ::mapLibreMap.isInitialized) {
                    if (mapLibreMap.locationComponent.isLocationComponentActivated && mapLibreMap.locationComponent.isLocationComponentEnabled) {
                        mapLibreMap.locationComponent.forceLocationUpdate(lastGps)
                    }
                }
                locationManager.requestLocationUpdates(
                    LocationManager.GPS_PROVIDER,
                    minTimeMs,
                    minDistanceM,
                    nativeGpsListener,
                    Looper.getMainLooper()
                )
            } else if (locationManager.isProviderEnabled(LocationManager.NETWORK_PROVIDER)) {
                val lastNetwork = locationManager.getLastKnownLocation(LocationManager.NETWORK_PROVIDER)
                if (lastNetwork != null && ::mapLibreMap.isInitialized) {
                    if (mapLibreMap.locationComponent.isLocationComponentActivated && mapLibreMap.locationComponent.isLocationComponentEnabled) {
                        mapLibreMap.locationComponent.forceLocationUpdate(lastNetwork)
                    }
                }
                locationManager.requestLocationUpdates(
                    LocationManager.NETWORK_PROVIDER,
                    minTimeMs,
                    minDistanceM,
                    nativeGpsListener,
                    Looper.getMainLooper()
                )
            }
        } catch (e: SecurityException) {
            android.util.Log.e("OfflineGPS", "Failed to request native location updates", e)
        }
    }

    private fun stopGpsUpdates() {
        val locationManager = getSystemService(Context.LOCATION_SERVICE) as? LocationManager
        try {
            locationManager?.removeUpdates(nativeGpsListener)
        } catch (e: Exception) {
            // Ignore
        }
    }

    override fun dispatchTouchEvent(ev: MotionEvent): Boolean {
        val activeDragId = draggingWaypointId
        if (activeDragId != null && ::mapLibreMap.isInitialized) {
            when (ev.actionMasked) {
                MotionEvent.ACTION_MOVE -> {
                    val latLng = mapLibreMap.projection.fromScreenLocation(PointF(ev.x, ev.y))
                    val index = waypointFeatures.indexOfFirst {
                        it.getStringProperty("id") == activeDragId
                    }
                    if (index != -1) {
                        val existing = waypointFeatures[index]
                        val newPoint = Point.fromLngLat(latLng.longitude, latLng.latitude)
                        val updated = Feature.fromGeometry(
                            newPoint,
                            existing.properties(),
                            existing.id()
                        ).apply {
                            addStringProperty(
                                "coords",
                                String.format(Locale.US, "%.4f, %.4f", latLng.latitude, latLng.longitude)
                            )
                        }
                        waypointFeatures[index] = updated
                        mapLibreMap.getStyle { style ->
                            refreshWaypointLayers(style)
                        }
                    }
                }
                MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                    draggingWaypointId = null
                    saveWaypoints()
                    val movedFeature = waypointFeatures.firstOrNull {
                        it.getStringProperty("id") == activeDragId
                    }
                    if (movedFeature != null) {
                        showTooltip(mapLibreMap, movedFeature)
                    }
                }
            }
        } else if (ev.actionMasked == MotionEvent.ACTION_UP || ev.actionMasked == MotionEvent.ACTION_CANCEL) {
            draggingWaypointId = null
        }
        return super.dispatchTouchEvent(ev)
    }

    override fun onLowMemory() {
        super.onLowMemory()
        mapView.onLowMemory()
    }

    override fun onDestroy() {
        super.onDestroy()
        /*mapView.getMapAsync { map ->
            map.locationComponent.locationEngine?.removeLocationUpdates(hudLocationCallback)
        }
        hudBitmapCache.evictAll()*/
        mapView.onDestroy()
    }

    override fun onSaveInstanceState(outState: Bundle) {
        super.onSaveInstanceState(outState)
        mapView.onSaveInstanceState(outState)
    }

/*    private fun initMap() {
        // If the map is already set up, just enable the location dot if permission was newly granted
        if (isMapInitialized) {
            mapView.getMapAsync { map ->
                map.getStyle { style ->
                    if (hasLocationPermission()) {
                        enableLocationComponent(map, style)
                    }
                }
            }
            return
        }
        isMapInitialized = true

        mapView.getMapAsync { map ->
            val styleBuilder = Style.Builder().fromUri(styleUrl)
            map.setStyle(styleBuilder) { style ->
                // 1. Add the MapLibre Scale Bar
                val density = resources.displayMetrics.density
                val scaleBarPlugin = ScaleBarPlugin(mapView, map)
                val scaleBarOptions = ScaleBarOptions(this).apply {
                    //setTextColor(R.color.scale_bar_text)
                    setTextSize(12f * density)
                    setBarHeight(4f * density)
                    setBorderWidth(1.5f * density)
                    setRefreshInterval(15)
                    setMarginTop(40f * density)
                    setMarginLeft(16f * density)
                    //setMetricTable(true) // Meters and kilometers
                }
                scaleBarPlugin.create(scaleBarOptions)

                // 2. Restore saved contours & camera (or fall back to default world view)
                val prefs = getSharedPreferences("terrain_prefs", MODE_PRIVATE)
                val savedFileName = prefs.getString("last_contour_file", null)
                val savedFile = savedFileName?.let { File(File(filesDir, "contours"), it) }

                if (savedFile != null && savedFile.exists()) {
                    val savedLat = prefs.getFloat("last_lat", 0f).toDouble()
                    val savedLon = prefs.getFloat("last_lon", 0f).toDouble()

                    map.cameraPosition = CameraPosition.Builder()
                        .target(LatLng(savedLat, savedLon))
                        .zoom(13.0)
                        .build()

                    addTerrainAndContoursToMap(style, savedFile)
                } else {
                    map.cameraPosition = CameraPosition.Builder()
                        .target(LatLng(0.0, 0.0))
                        .zoom(1.0)
                        .build()
                }

                // 3. Enable blue GPS dot if location permission is granted
                if (hasLocationPermission()) {
                    enableLocationComponent(map, style)
                }
            }
        }
    }*/

    @SuppressLint("ClickableViewAccessibility")
    private fun setupWaypoints(map: MapLibreMap, style: Style) {
        // 1. Register a built-in pin icon on the map style
        /*val pinDrawable = ContextCompat.getDrawable(this, android.R.drawable.ic_menu_mylocation)?.apply {
            setTint("#D32F2F".toColorInt()) // High-contrast red pin
        }
        if (pinDrawable != null) {
            style.addImage("waypoint-pin", pinDrawable)
        }*/

/*        style.removeLayer("waypoints-layer")
        style.removeLayer("route-line-layer")
        style.removeSource("waypoints-source")
        style.removeSource("route-line-source")
        style.removeImage("waypoint-pin")

        style.addImage("waypoint-pin", createWaypointPinBitmap())

        style.addSource(GeoJsonSource("route-line-source"))
        style.addSource(GeoJsonSource("waypoints-source"))

        style.addLayer(
            LineLayer("route-line-layer", "route-line-source").withProperties(
                lineColor("#E53935".toColorInt()),
                lineWidth(3f),
                lineDasharray(arrayOf(2f, 1.5f))
            )
        )

        style.addLayer(
            SymbolLayer("waypoints-layer", "waypoints-source").withProperties(
                iconImage("waypoint-pin"),
                iconAnchor(org.maplibre.android.style.layers.Property.ICON_ANCHOR_BOTTOM),
                iconAllowOverlap(true),
                iconIgnorePlacement(true)
            )
        )*/

        loadWaypoints(style)

        // 3. Long-press anywhere on the map to drop a new waypoint, or drag an existing one
        map.addOnMapLongClickListener { latLng ->
            val screenPt = map.projection.toScreenLocation(latLng)
            val hitRadius = 24f * resources.displayMetrics.density
            val hitBox = android.graphics.RectF(
                screenPt.x - hitRadius, screenPt.y - hitRadius,
                screenPt.x + hitRadius, screenPt.y + hitRadius
            )

            val hits = map.queryRenderedFeatures(hitBox, "waypoints-layer")
            if (hits.isNotEmpty()) {
                val hitId = hits.first().getStringProperty("id")
                if (hitId != null) {
                    draggingWaypointId = hitId
                    selectedWaypoint = null
                    waypointTooltip.visibility = View.GONE
                    mapView.performHapticFeedback(HapticFeedbackConstants.LONG_PRESS)
                    return@addOnMapLongClickListener true
                }
            }

            //val index = waypointFeatures.size + 1
            val uniqueId = "wp_${System.currentTimeMillis()}"
            val displayIndex = waypointFeatures.size + 1
            val point = Point.fromLngLat(latLng.longitude, latLng.latitude)
            val feature = Feature.fromGeometry(point).apply {
                addStringProperty("id", uniqueId) //"wp_$index")
                addStringProperty("title", "Waypoint $displayIndex")
                addStringProperty(
                    "coords",
                    String.format(Locale.US, "%.4f, %.4f", latLng.latitude, latLng.longitude))
            }
            waypointFeatures.add(feature)
            saveWaypoints()
            map.getStyle { activeStyle ->
                refreshWaypointLayers(activeStyle)
            }
            showTooltip(map, feature)
            true
        }

        // 4. Tap an existing marker to show its tooltip (with a 24dp finger hit-box)
        map.addOnMapClickListener { latLng ->
            val screenPt = map.projection.toScreenLocation(latLng)
            val hitRadius = 24f * resources.displayMetrics.density
            val hitBox = android.graphics.RectF(
                screenPt.x - hitRadius, screenPt.y - hitRadius,
                screenPt.x + hitRadius, screenPt.y + hitRadius
            )

            val hits = map.queryRenderedFeatures(hitBox, "waypoints-layer")
            if (hits.isNotEmpty()) {
                showTooltip(map, hits.first())
                true
            } else {
                selectedWaypoint = null
                waypointTooltip.visibility = View.GONE
                false
            }
        }

        // 5. Keep the tooltip anchored above the pin as the user pans/zooms
        map.addOnCameraMoveListener {
            selectedWaypoint?.let { updateTooltipPosition(map, it) }
        }

        // 6. Drag a long-pressed pin across the map
        mapView.setOnTouchListener { _, event ->
            val activeDragId = draggingWaypointId ?: return@setOnTouchListener false
            when (event.actionMasked) {
                MotionEvent.ACTION_MOVE -> {
                    val latLng = map.projection.fromScreenLocation(PointF(event.x, event.y))
                    val index = waypointFeatures.indexOfFirst {
                        it.getStringProperty("id") == activeDragId
                    }
                    if (index != -1) {
                        val existing = waypointFeatures[index]
                        val newPoint = Point.fromLngLat(latLng.longitude, latLng.latitude)
                        val updated = Feature.fromGeometry(
                            newPoint,
                            existing.properties(),
                            existing.id()
                        ).apply {
                            addStringProperty(
                                "coords",
                                String.format(Locale.US, "%.4f, %.4f", latLng.latitude, latLng.longitude)
                            )
                        }
                        waypointFeatures[index] = updated
                        refreshWaypointLayers(style)
                    }
                    true
                }
                MotionEvent.ACTION_UP, MotionEvent.ACTION_CANCEL -> {
                    draggingWaypointId = null
                    saveWaypoints()
                    val movedFeature = waypointFeatures.firstOrNull {
                        it.getStringProperty("id") == activeDragId
                    }
                    if (movedFeature != null) {
                        showTooltip(map, movedFeature)
                    }
                    true
                }
                else -> true
            }
        }
    }

    private fun moveToCurrentLocation() {
        val finePermGranted = ContextCompat.checkSelfPermission(
            this@MainActivity,
            Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED
        val coarsePermGranted = ContextCompat.checkSelfPermission(
            this@MainActivity,
            Manifest.permission.ACCESS_COARSE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED

        if (finePermGranted || coarsePermGranted) {
            val locationManager = getSystemService(Context.LOCATION_SERVICE) as? LocationManager
            val directGpsLoc = try {
                locationManager?.getLastKnownLocation(LocationManager.GPS_PROVIDER)
                    ?: locationManager?.getLastKnownLocation(LocationManager.NETWORK_PROVIDER)
            } catch (e: SecurityException) {
                null
            }

            if (directGpsLoc != null) {
                mapView.getMapAsync { map ->
                    map.cameraPosition = CameraPosition.Builder()
                        .target(LatLng(directGpsLoc.latitude, directGpsLoc.longitude))
                        .zoom(12.0)
                        .build()
                }
            } else {
                fusedLocationClient.lastLocation.addOnSuccessListener { loc ->
                    if (loc != null) {
                        mapView.getMapAsync { map ->
                            map.cameraPosition = CameraPosition.Builder()
                                .target(LatLng(loc.latitude, loc.longitude))
                                .zoom(12.0)
                                .build()
                        }
                    } else {
                        val cts = CancellationTokenSource()
                        fusedLocationClient.getCurrentLocation(
                            Priority.PRIORITY_HIGH_ACCURACY,
                            cts.token
                        ).addOnSuccessListener { freshLoc ->
                            if (freshLoc != null) {
                                mapView.getMapAsync { map ->
                                    map.cameraPosition = CameraPosition.Builder()
                                        .target(LatLng(freshLoc.latitude, freshLoc.longitude))
                                        .zoom(12.0)
                                        .build()
                                }
                            } else {
                                Snackbar.make(
                                    findViewById(android.R.id.content),
                                    "Unable to obtain location",
                                    Snackbar.LENGTH_LONG
                                ).show()
                            }
                        }.addOnFailureListener {
                            Snackbar.make(
                                findViewById(android.R.id.content),
                                "Unable to obtain location",
                                Snackbar.LENGTH_LONG
                            ).show()
                        }
                    }
                }.addOnFailureListener {
                    Snackbar.make(
                        findViewById(android.R.id.content),
                        "Unable to obtain location",
                        Snackbar.LENGTH_LONG
                    ).show()
                }
            }
        } else {
            locationPermissionLauncher.launch(
                arrayOf(
                    Manifest.permission.ACCESS_FINE_LOCATION,
                    Manifest.permission.ACCESS_COARSE_LOCATION
                )
            )
        }
    }

    @SuppressLint("MissingPermission")
    private fun enableLocationComponent(map: MapLibreMap, style: Style) {
        val hasPermission = ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED || ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_COARSE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED

        if (!hasPermission) return

        val locationComponent = map.locationComponent
        if (!locationComponent.isLocationComponentActivated) {
            val activationOptions = LocationComponentActivationOptions
                .builder(this, style)
                .useDefaultLocationEngine(false)
                .build()
            locationComponent.activateLocationComponent(activationOptions)
        }

        locationComponent.isLocationComponentEnabled = true
        locationComponent.cameraMode = CameraMode.NONE // Keeps free panning/zooming
        locationComponent.renderMode = RenderMode.COMPASS // Blue dot + directional cone

        startGpsUpdates()
        registerGnssCallback()
    }

    private suspend fun downloadTerrainAndBuildContours(lat: Double, lon: Double): FeatureCollection {
        // 1. Define a cache file based on coordinates, box size, and zoom level
        val contourFile = getContourFile(lat, lon)

        // 2. Return cached contours immediately if they already exist on disk
        if (contourFile.exists() && contourFile.length() > 100) {
            return FeatureCollection.fromJson(contourFile.readText())
        }

        val halfKm = boxSizeKm / 2.0
        val latDelta = halfKm / 111.32
        val lonDelta = halfKm / (111.32 * cos(Math.toRadians(lat)))

        val minLat = lat - latDelta
        val maxLat = lat + latDelta
        val minLon = lon - lonDelta
        val maxLon = lon + lonDelta

        val minTileX = lonToTileX(minLon, zoomLevel)
        val maxTileX = lonToTileX(maxLon, zoomLevel)
        val minTileY = latToTileY(maxLat, zoomLevel)
        val maxTileY = latToTileY(minLat, zoomLevel)

        val totalTiles = (maxTileX - minTileX + 1) * (maxTileY - minTileY + 1)
        var completedTiles = 0

        val tileSize = 256
        val cols = (maxTileX - minTileX + 1) * tileSize
        val rows = (maxTileY - minTileY + 1) * tileSize
        val elevationGrid = FloatArray(cols * rows)

        val cacheDir = File(filesDir, "terrarium_tiles/$zoomLevel").apply { mkdirs() }

        runOnUiThread {
            downloadButton.isEnabled = false
            downloadButton.text = getString(R.string.downloading_progress, completedTiles, totalTiles)
        }

        for (ty in minTileY..maxTileY) {
            for (tx in minTileX..maxTileX) {
                val tileFile = File(cacheDir, "${tx}_${ty}.png")
                if (!tileFile.exists()) {
                    val host = "s3.amazonaws.com"
                    val bucketPath = "elevation-tiles-prod/terrarium"
                    val tileUrl = "https://$host/$bucketPath/$zoomLevel/$tx/$ty.png"
                    try {
                        URL(tileUrl).openStream().use { input ->
                            FileOutputStream(tileFile).use { output -> input.copyTo(output) }
                        }
                    } catch (e: Exception) {
                        if (tileFile.exists()) {
                            tileFile.delete()
                        }
                        val errorMsg = e.localizedMessage ?: "Network error"
                        runOnUiThread {
                            Toast.makeText(
                                this@MainActivity,
                                getString(R.string.tile_download_failed, errorMsg),
                                Toast.LENGTH_LONG
                            ).show()
                        }
                        throw e
                    }
                }

                val bitmap = BitmapFactory.decodeFile(tileFile.absolutePath)
                if (bitmap == null) {
                    if (tileFile.exists()) {
                        tileFile.delete()
                    }
                    val errorMsg = "Corrupted image file (${tx}_${ty}.png)"
                    runOnUiThread {
                        Toast.makeText(
                            this@MainActivity,
                            getString(R.string.tile_download_failed, errorMsg),
                            Toast.LENGTH_LONG
                        ).show()
                    }
                    throw IOException(errorMsg)
                }

                val pixels = IntArray(tileSize * tileSize)
                bitmap.getPixels(pixels, 0, tileSize, 0, 0, tileSize, tileSize)

                val gridOffsetX = (tx - minTileX) * tileSize
                val gridOffsetY = (ty - minTileY) * tileSize

                for (py in 0 until tileSize) {
                    for (px in 0 until tileSize) {
                        val pixel = pixels[py * tileSize + px]
                        val r = Color.red(pixel)
                        val g = Color.green(pixel)
                        val b = Color.blue(pixel)
                        val elevation = (r * 256f + g + b / 256f) - 32768f

                        val gx = gridOffsetX + px
                        val gy = gridOffsetY + py
                        elevationGrid[gy * cols + gx] = elevation
                    }
                }
                bitmap.recycle()

                completedTiles++
                runOnUiThread {
                    downloadButton.isEnabled = false
                    downloadButton.text = getString(R.string.downloading_progress, completedTiles, totalTiles)
                }
            }
        }

        runOnUiThread {
            downloadButton.isEnabled = false
            downloadButton.text = getString(R.string.calculating_contours_progress, 0)
        }

        val contours = withContext(Dispatchers.Default) {
            generateContourFeatures(
                grid = elevationGrid,
                cols = cols,
                rows = rows,
                minTileX = minTileX,
                minTileY = minTileY,
                zoom = zoomLevel,
                intervalMeters = 20f,
                majorIntervalMeters = 100f,
                onProgress = { progress ->
                    runOnUiThread {
                        downloadButton.isEnabled = false
                        downloadButton.text = getString(R.string.calculating_contours_progress, progress)
                    }
                }
            )
        }

        if (contours.features()?.isNotEmpty() == true) {
            writeContoursToFile(contours, contourFile)
        }

        contourFile.writeText(contours.toJson())

        return contours
    }

    private fun generateContourFeatures(
        grid: FloatArray,
        cols: Int,
        rows: Int,
        minTileX: Int,
        minTileY: Int,
        zoom: Int,
        intervalMeters: Float,
        majorIntervalMeters: Float,
        onProgress: (Int) -> Unit = {}
    ): FeatureCollection {
        val features = mutableListOf<Feature>()
        val minEle = grid.minOrNull() ?: 0f
        val maxEle = grid.maxOrNull() ?: 2000f
        val relief = maxEle - minEle

        // Use 50m contours in steep alpine terrain (>1000m relief), 20m in gentler terrain
        val effectiveInterval = if (relief > 1000f) 50f else intervalMeters
        val effectiveMajor = if (relief > 1000f) 250f else majorIntervalMeters

        val startLevel = ceil(minEle / effectiveInterval) * effectiveInterval
        val endLevel = floor(maxEle / effectiveInterval) * effectiveInterval

        val totalSteps = if (endLevel >= startLevel) {
            maxOf(1, ((endLevel - startLevel) / effectiveInterval).toInt() + 1)
        } else {
            1
        }
        var completedSteps = 0

        onProgress(0)

        val step = 2

        var level = startLevel
        while (level <= endLevel) {
            val isMajor = (level % effectiveMajor == 0f)
            val levelLines = mutableListOf<LineString>()

            for (y in 0 until rows - step step step) {
                for (x in 0 until cols - step step step) {
                    val v0 = grid[y * cols + x]
                    val v1 = grid[y * cols + (x + step)]
                    val v2 = grid[(y + step) * cols + (x + step)]
                    val v3 = grid[(y + step) * cols + x]

                    var caseIndex = 0
                    if (v0 >= level) caseIndex = caseIndex or 1
                    if (v1 >= level) caseIndex = caseIndex or 2
                    if (v2 >= level) caseIndex = caseIndex or 4
                    if (v3 >= level) caseIndex = caseIndex or 8

                    if (caseIndex == 0 || caseIndex == 15) continue

                    fun interp(valA: Float, valB: Float): Float =
                        if (abs(valB - valA) < 1e-5f) 0.5f else (level - valA) / (valB - valA)

                    val top = Point.fromLngLat(
                        pixelXToLon(minTileX * 256.0 + x + interp(v0, v1) * step, zoom),
                        pixelYToLat(minTileY * 256.0 + y, zoom)
                    )
                    val right = Point.fromLngLat(
                        pixelXToLon(minTileX * 256.0 + x + step, zoom),
                        pixelYToLat(minTileY * 256.0 + y + interp(v1, v2) * step, zoom)
                    )
                    val bottom = Point.fromLngLat(
                        pixelXToLon(minTileX * 256.0 + x + interp(v3, v2) * step, zoom),
                        pixelYToLat(minTileY * 256.0 + y + step, zoom)
                    )
                    val left = Point.fromLngLat(
                        pixelXToLon(minTileX * 256.0 + x, zoom),
                        pixelYToLat(minTileY * 256.0 + y + interp(v0, v3) * step, zoom)
                    )

                    val segments = when (caseIndex) {
                        1, 14 -> listOf(left to top)
                        2, 13 -> listOf(top to right)
                        3, 12 -> listOf(left to right)
                        4, 11 -> listOf(right to bottom)
                        5 -> listOf(left to top, right to bottom)
                        6, 9 -> listOf(top to bottom)
                        7, 8 -> listOf(left to bottom)
                        10 -> listOf(top to right, left to bottom)
                        else -> emptyList()
                    }

                    for ((p1, p2) in segments) {
                        levelLines.add(LineString.fromLngLats(listOf(p1, p2)))
                    }
                }
            }
            if (levelLines.isNotEmpty()) {
                val feature = Feature.fromGeometry(MultiLineString.fromLineStrings(levelLines))
                feature.addNumberProperty("ele", level.toInt())
                feature.addBooleanProperty("is_major", isMajor)
                features.add(feature)
            }
            completedSteps++
            val percent = ((completedSteps * 100) / totalSteps).coerceIn(0, 100)
            onProgress(percent)

            level += effectiveInterval
        }
        return FeatureCollection.fromFeatures(features)
    }

    private fun addTerrainAndContoursToMap(style: Style, contourFile: File) {
        val localTileTemplate = "file://${filesDir.absolutePath}/terrarium_tiles/{z}/{x}_{y}.png"

        val demTileSet = TileSet("2.1.0", localTileTemplate).apply {
            encoding = "terrarium"
            minZoom = zoomLevel.toFloat()
            maxZoom = zoomLevel.toFloat()
        }

        style.removeLayer("contour-labels-layer")
        style.removeLayer("contour-lines-layer")
        style.removeLayer("cypress-hillshade")
        style.removeSource("cypress-contours")
        style.removeSource("terrarium-dem")

        style.addSource(RasterDemSource("terrarium-dem", demTileSet, 256))
        style.addLayer(
            HillshadeLayer("cypress-hillshade", "terrarium-dem").withProperties(
                hillshadeExaggeration(0.4f)
            )
        )

        if (contourFile.exists()) {
            val loadedContours = FeatureCollection.fromJson(contourFile.readText())
            style.addSource(GeoJsonSource("cypress-contours", loadedContours))

            style.addLayer(
                LineLayer("contour-lines-layer", "cypress-contours").withProperties(
                    lineColor(
                        switchCase(
                            get("is_major"),
                            color("#5D4037".toColorInt()),
                            color("#8D6E63".toColorInt())
                        )
                    ),
                    lineWidth(
                        switchCase(
                            get("is_major"),
                            literal(1.8f),
                            literal(0.8f)
                        )
                    ),
                    lineOpacity(0.85f)
                )
            )

            if (isNetworkAvailable()) {
                style.addLayer(
                    SymbolLayer("contour-labels-layer", "cypress-contours")
                        .withFilter(eq(get("is_major"), literal(true)))
                        .withProperties(
                            symbolPlacement("line"),
                            textField(concat(toString(get("ele")), literal("m"))),
                            textSize(10f),
                            textFont(arrayOf("Noto Sans Regular")),
                            textColor("#3E2723".toColorInt()),
                            textHaloColor(Color.WHITE),
                            textHaloWidth(1.5f)
                        )
                )
            }
        }
    }

    private fun lonToTileX(lon: Double, zoom: Int): Int =
        floor((lon + 180.0) / 360.0 * (1 shl zoom)).toInt()

    private fun latToTileY(lat: Double, zoom: Int): Int {
        val rad = Math.toRadians(lat)
        return floor((1.0 - ln(tan(rad) + 1.0 / cos(rad)) / PI) / 2.0 * (1 shl zoom)).toInt()
    }

    private fun pixelXToLon(pixelX: Double, zoom: Int): Double =
        (pixelX / (256.0 * (1 shl zoom))) * 360.0 - 180.0

    private fun pixelYToLat(pixelY: Double, zoom: Int): Double {
        val n = PI - 2.0 * PI * pixelY / (256.0 * (1 shl zoom))
        return Math.toDegrees(atan(sinh(n)))
    }

    private fun isNetworkAvailable(): Boolean {
        val cm = getSystemService(android.net.ConnectivityManager::class.java)
        val network = cm.activeNetwork ?: return false
        val caps = cm.getNetworkCapabilities(network) ?: return false
        return caps.hasCapability(android.net.NetworkCapabilities.NET_CAPABILITY_INTERNET)
    }

    private fun getContourFile(lat: Double, lon: Double): File {
        val contourDir = File(filesDir, "contours").apply { mkdirs() }
        val fileName =
            "contours_${"%.4f".format(lat)}_${"%.4f".format(lon)}_${boxSizeKm}km_z$zoomLevel.geojson"
        return File(contourDir, fileName)
    }

    private fun writeContoursToFile(contours: FeatureCollection, file: File) {
        JsonWriter(file.bufferedWriter()).use { writer ->
            writer.beginObject()
            writer.name("type").value("FeatureCollection")
            writer.name("features")
            writer.beginArray()

            for (feature in contours.features().orEmpty()) {
                val multiLine = feature.geometry() as? MultiLineString ?: continue
                writer.beginObject()
                writer.name("type").value("Feature")

                writer.name("properties")
                writer.beginObject()
                writer.name("ele").value(feature.getNumberProperty("ele")?.toInt() ?: 0)
                writer.name("is_major").value(feature.getBooleanProperty("is_major") ?: false)
                writer.endObject()

                writer.name("geometry")
                writer.beginObject()
                writer.name("type").value("MultiLineString")
                writer.name("coordinates")
                writer.beginArray()
                for (line in multiLine.coordinates()) {
                    writer.beginArray()
                    for (pt in line) {
                        writer.beginArray()
                        // Rounding to 6 decimals (~11cm) halves string formatting work & file size
                        writer.value(Math.round(pt.longitude() * 1_000_000.0) / 1_000_000.0)
                        writer.value(Math.round(pt.latitude() * 1_000_000.0) / 1_000_000.0)
                        writer.endArray()
                    }
                    writer.endArray()
                }
                writer.endArray()
                writer.endObject()

                writer.endObject()
            }

            writer.endArray()
            writer.endObject()
        }
    }

    private fun styleFloatingButton(
        button: Button,
        bgColorHex: String = "#FFFFFF",
        textColorHex: String = "#1F2937",
        borderColorHex: String = "#D1D5DB"
    ) {
        val density = resources.displayMetrics.density
        val cornerRadiusPx = 24f * density // Rounded pill shape
        val strokeWidthPx = (1f * density).toInt()
        val horizontalPad = (18f * density).toInt()
        val verticalPad = (10f * density).toInt()

        val shape = android.graphics.drawable.GradientDrawable().apply {
            shape = android.graphics.drawable.GradientDrawable.RECTANGLE
            cornerRadius = cornerRadiusPx
            setColor(bgColorHex.toColorInt())
            setStroke(strokeWidthPx, borderColorHex.toColorInt())
        }

        button.apply {
            background = shape
            setTextColor(textColorHex.toColorInt())
            textSize = 13f
            isAllCaps = false // Keeps "Downloaded" instead of "DOWNLOADED"
            typeface = android.graphics.Typeface.DEFAULT_BOLD
            elevation = 6f * density // Drop shadow so it floats above the map
            setPadding(horizontalPad, verticalPad, horizontalPad, verticalPad)
            minHeight = 0
            minimumHeight = 0
        }
    }

    private fun refreshWaypointLayers(style: Style) {
        ensureWaypointLayers(style)
        style.getSourceAs<GeoJsonSource>("waypoints-source")
            ?.setGeoJson(FeatureCollection.fromFeatures(waypointFeatures))

        // Connect waypoints with a polyline whenever 2 or more exist
        val points = waypointFeatures.mapNotNull { it.geometry() as? Point }
        val lineCollection = if (points.size >= 2) {
            FeatureCollection.fromFeature(Feature.fromGeometry(LineString.fromLngLats(points)))
        } else {
            FeatureCollection.fromFeatures(emptyList())
        }
        style.getSourceAs<GeoJsonSource>("route-line-source")?.setGeoJson(lineCollection)
    }

    private fun showTooltip(map: MapLibreMap, feature: Feature) {
        selectedWaypoint = feature
        val title = feature.getStringProperty("title") ?: "Waypoint"
        val coords = feature.getStringProperty("coords") ?: ""
        val meters = calculateDistanceFromStartMeters(feature)
        val distance = if (meters <= 0.0) {
            "Start"
        } else if (meters < 1000.0) {
            String.format(Locale.US, "%.0f m from start", meters)
        } else {
            String.format(Locale.US, "%.2f km from start", meters / 1000.0)
        }
        val pt = feature.geometry() as? Point
        val ele = pt?.let {
            getElevationAt(it.latitude(), it.longitude())
        }
        val gain = calculateElevationGainMeters(feature)
        var statsLine = distance
        if (ele != null) {
            val elevText = if (gain != null && (gain > 0f || meters > 0.0)) {
                String.format(Locale.US, "%.0f m elev (+%.0f m gain)", ele, gain)
            } else {
                String.format(Locale.US, "%.0f m elev", ele)
            }
            statsLine = "$distance\n$elevText"
        }

        val fullText = "$title\n$coords\n$statsLine\nTap to delete"
        val spannable = android.text.SpannableString(fullText).apply {
            val start = fullText.indexOf("Tap to delete")
            setSpan(
                android.text.style.ForegroundColorSpan("#DC2626".toColorInt()),
                start,
                fullText.length,
                android.text.Spanned.SPAN_EXCLUSIVE_EXCLUSIVE
            )
        }

        waypointTooltip.text = spannable
        waypointTooltip.visibility = View.VISIBLE
        updateTooltipPosition(map, feature)
    }

    /*private fun showTooltip(map: MapLibreMap, feature: Feature) {
        selectedWaypoint = feature
        val title = feature.getStringProperty("title") ?: "Waypoint"
        val coords = feature.getStringProperty("coords") ?: ""
        waypointTooltip.text = "$title\n$coords"
        waypointTooltip.visibility = View.VISIBLE
        updateTooltipPosition(map, feature)
    }*/

    private fun updateTooltipPosition(map: MapLibreMap, feature: Feature) {
        val pt = feature.geometry() as? Point ?: return
        val screenLoc = map.projection.toScreenLocation(LatLng(pt.latitude(), pt.longitude()))
        waypointTooltip.post {
            waypointTooltip.x = screenLoc.x - (waypointTooltip.width / 2f)
            waypointTooltip.y = screenLoc.y - waypointTooltip.height - (28f * resources.displayMetrics.density)
        }
    }

    private fun hasLocationPermission(): Boolean {
        val finePermGranted = ContextCompat.checkSelfPermission(
            this@MainActivity,
            Manifest.permission.ACCESS_FINE_LOCATION
        ) ==
                PackageManager.PERMISSION_GRANTED
        val coarsePermGranted = ContextCompat.checkSelfPermission(
            this@MainActivity,
            Manifest.permission.ACCESS_COARSE_LOCATION
        ) ==
                PackageManager.PERMISSION_GRANTED
        if (finePermGranted || coarsePermGranted) {
            return true
        } else {
            return false
        }
    }

    private fun createWaypointPinBitmap(): android.graphics.Bitmap {
        val density = resources.displayMetrics.density
        val width = (32 * density).toInt()
        val height = (40 * density).toInt()
        val bitmap = createBitmap(width, height)
        val canvas = android.graphics.Canvas(bitmap)

        val cx = width / 2f
        val cy = width / 2f
        val radius = (width / 2f) - (2 * density)

        val fillPaint = android.graphics.Paint(android.graphics.Paint.ANTI_ALIAS_FLAG).apply {
            color = "#D32F2F".toColorInt() // Bold crimson red
            style = android.graphics.Paint.Style.FILL
        }
        val strokePaint = android.graphics.Paint(android.graphics.Paint.ANTI_ALIAS_FLAG).apply {
            color = Color.WHITE
            strokeWidth = 2.5f * density
            style = android.graphics.Paint.Style.STROKE
        }

        // Teardrop pointer triangle at the bottom
        val path = android.graphics.Path().apply {
            moveTo(cx - radius * 0.7f, cy + radius * 0.4f)
            lineTo(cx, height.toFloat() - (1 * density))
            lineTo(cx + radius * 0.7f, cy + radius * 0.4f)
            close()
        }
        canvas.drawPath(path, fillPaint)
        canvas.drawPath(path, strokePaint)

        // Main pin circle + white border + white center dot
        canvas.drawCircle(cx, cy, radius, fillPaint)
        canvas.drawCircle(cx, cy, radius, strokePaint)

        fillPaint.color = Color.WHITE
        canvas.drawCircle(cx, cy, radius * 0.35f, fillPaint)

        return bitmap
    }

    private fun ensureWaypointLayers(style: Style) {
        if (style.getImage("waypoint-pin") == null) {
            style.addImage("waypoint-pin", createWaypointPinBitmap())
        }
        if (style.getSource("route-line-source") == null) {
            style.addSource(GeoJsonSource("route-line-source"))
        }
        if (style.getSource("waypoints-source") == null) {
            style.addSource(GeoJsonSource("waypoints-source"))
        }
        if (style.getLayer("route-line-layer") == null) {
            style.addLayer(
                LineLayer("route-line-layer", "route-line-source").withProperties(
                    lineColor("#E53935".toColorInt()),
                    lineWidth(3f),
                    lineDasharray(arrayOf(2f, 1.5f))
                )
            )
        }
        if (style.getLayer("waypoints-layer") == null) {
            style.addLayer(
                SymbolLayer("waypoints-layer", "waypoints-source").withProperties(
                    iconImage("waypoint-pin"),
                    iconAnchor(org.maplibre.android.style.layers.Property.ICON_ANCHOR_BOTTOM),
                    iconAllowOverlap(true),
                    iconIgnorePlacement(true)
                )
            )
        }
    }

    override fun onAccuracyChanged(p0: Sensor?, p1: Int) {

    }

    override fun onSensorChanged(event: SensorEvent?) {

        if (event == null) return

        when (event.sensor.type) {
            Sensor.TYPE_ACCELEROMETER -> {
                accelXHistory.addLast(event.values[0])
                if (accelXHistory.size > HISTORY_SIZE) {
                    accelXHistory.removeFirst()
                }
                gravity[0] = accelXHistory.average().toFloat()
                accelYHistory.addLast(event.values[1])
                if (accelYHistory.size > HISTORY_SIZE) {
                    accelYHistory.removeFirst()
                }
                gravity[1] = accelYHistory.average().toFloat()
                accelZHistory.addLast(event.values[2])
                if (accelZHistory.size > HISTORY_SIZE) {
                    accelZHistory.removeFirst()
                }
                gravity[2] = accelZHistory.average().toFloat()
            }

            Sensor.TYPE_MAGNETIC_FIELD -> {
                magnetXHistory.addLast(event.values[0])
                if (magnetXHistory.size > HISTORY_SIZE) {
                    magnetXHistory.removeFirst()
                }
                geomagnetic[0] = magnetXHistory.average().toFloat()
                magnetYHistory.addLast(event.values[1])
                if (magnetYHistory.size > HISTORY_SIZE) {
                    magnetYHistory.removeFirst()
                }
                geomagnetic[1] = magnetYHistory.average().toFloat()
                magnetZHistory.addLast(event.values[2])
                if (magnetZHistory.size > HISTORY_SIZE) {
                    magnetZHistory.removeFirst()
                }
                geomagnetic[2] = magnetZHistory.average().toFloat()
            }
        }
        if (SensorManager.getRotationMatrix(
                rotationMatrix,
                inclinationMatrix,
                gravity,
                geomagnetic
            )
        ) {
            SensorManager.getOrientation(rotationMatrix, orientation)

            var bearing = Math.toDegrees(
                orientation[0].toDouble()
            ).toFloat()

            bearing = (bearing + 360f) % 360f

            if (::mapLibreMap.isInitialized && compassMode) {
                val current = mapLibreMap.cameraPosition

                val position = CameraPosition.Builder(current)
                    .bearing(bearing.toDouble())
                    .build()

                mapLibreMap.animateCamera(
                    CameraUpdateFactory.newCameraPosition(position),
                    300
                )
            }
        }
    }

    private fun saveWaypoints() {
        val file = File(filesDir, "waypoints.geojson")
        val collection = FeatureCollection.fromFeatures(waypointFeatures)
        file.writeText(collection.toJson())
    }

    private fun loadWaypoints(style: Style) {
        val file = File(filesDir, "waypoints.geojson")
        if (file.exists()) {
            val collection = FeatureCollection.fromJson(file.readText())
            waypointFeatures.clear()
            collection.features()?.let { waypointFeatures.addAll(it) }
        }
        refreshWaypointLayers(style)
    }

    private fun deleteWaypoint(feature: Feature) {
        val idToRemove = feature.getStringProperty("id")
        waypointFeatures.removeAll { it.getStringProperty("id") == idToRemove }

        selectedWaypoint = null
        waypointTooltip.visibility = View.GONE

        saveWaypoints()

        mapLibreMap.getStyle { style ->
            refreshWaypointLayers(style)
        }
    }

    private fun calculateDistanceFromStartMeters(feature: Feature): Double {
        val targetId = feature.getStringProperty("id")
        val targetIndex = waypointFeatures.indexOfFirst {
            it.getStringProperty("id") == targetId
        }
        if (targetIndex <= 0) return 0.0
        var totalMeters = 0.0
        for (i in 1..targetIndex) {
            val prevPt = waypointFeatures[i - 1].geometry() as? Point
            val currPt = waypointFeatures[i].geometry() as? Point
            if (prevPt == null || currPt == null) continue
            val prevLatLng = LatLng(prevPt.latitude(), prevPt.longitude())
            val currLatLng = LatLng(currPt.latitude(), currPt.longitude())
            totalMeters += prevLatLng.distanceTo(currLatLng)
        }
        return totalMeters
    }

    private fun calculateElevationGainMeters(feature: Feature): Float? {
        val targetId = feature.getStringProperty("id")
        val targetIndex = waypointFeatures.indexOfFirst {
            it.getStringProperty("id") == targetId
        }
        if (targetIndex < 0) return null

        var prevEle = (waypointFeatures[0].geometry() as? Point)?.let {
            getElevationAt(it.latitude(), it.longitude())
        }
        if (targetIndex == 0) return if (prevEle != null) 0f else null

        var totalGain = 0f
        var hasValidSegment = false
        for (i in 1..targetIndex) {
            val currEle = (waypointFeatures[i].geometry() as? Point)?.let {
                getElevationAt(it.latitude(), it.longitude())
            }
            if (prevEle != null && currEle != null) {
                hasValidSegment = true
                val diff = currEle - prevEle
                if (diff > 0f) {
                    totalGain += diff
                }
            }
            prevEle = currEle
        }
        return if (hasValidSegment) totalGain else null
    }

    private fun getElevationAt(lat: Double, lon: Double): Float? {
        val tx = lonToTileX(lon, zoomLevel)
        val ty = latToTileY(lat, zoomLevel)
        val tileFile = File(
            filesDir,
            "terrarium_tiles/$zoomLevel/${tx}_${ty}.png")
        if (!tileFile.exists()) return null
        val exactTileX = (lon + 180.0) / 360.0 * (1 shl zoomLevel)
        val rad = Math.toRadians(lat)
        val exactTileY = (1.0 - ln(tan(rad) + 1.0 / cos(rad)) / PI) / 2.0 * (1 shl zoomLevel)
        val px = ((exactTileX - tx) * 256).toInt().coerceIn(0, 255)
        val py = ((exactTileY - ty) * 256).toInt().coerceIn(0, 255)
        val bitmap = BitmapFactory.decodeFile(tileFile.absolutePath) ?: return null
        val pixel = bitmap.getPixel(px, py)
        bitmap.recycle()
        val r = Color.red(pixel)
        val g = Color.green(pixel)
        val b = Color.blue(pixel)
        return (r * 256f + g + b / 256f) - 32768f
    }

    private fun exportWaypointsToGpx() {
        if (waypointFeatures.size < 2) {
            Toast.makeText(
                this,
                getString(R.string.export_gpx_min_waypoints),
                Toast.LENGTH_SHORT
            ).show()
            return
        }

        val wptBuilder = StringBuilder()
        val rteptBuilder = StringBuilder()

        waypointFeatures.forEachIndexed { index, feature ->
            val pt = feature.geometry() as? Point ?: return@forEachIndexed
            val lat = pt.latitude()
            val lon = pt.longitude()
            val rawTitle = feature.getStringProperty("title") ?: "Waypoint ${index + 1}"
            val escapedTitle = escapeXml(rawTitle)
            val ele = getElevationAt(lat, lon)
            val latStr = String.format(Locale.US, "%.6f", lat)
            val lonStr = String.format(Locale.US, "%.6f", lon)

            wptBuilder.append("  <wpt lat=\"$latStr\" lon=\"$lonStr\">\n")
            if (ele != null) {
                wptBuilder.append(String.format(Locale.US, "    <ele>%.1f</ele>\n", ele))
            }
            wptBuilder.append("    <name>$escapedTitle</name>\n")
            wptBuilder.append("  </wpt>\n")

            rteptBuilder.append("    <rtept lat=\"$latStr\" lon=\"$lonStr\">\n")
            if (ele != null) {
                rteptBuilder.append(String.format(Locale.US, "      <ele>%.1f</ele>\n", ele))
            }
            rteptBuilder.append("      <name>$escapedTitle</name>\n")
            rteptBuilder.append("    </rtept>\n")
        }

        val gpxXml = buildString {
            append("<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n")
            append("<gpx version=\"1.1\" creator=\"Field Map\" ")
            append("xmlns=\"http://www.topografix.com/GPX/1/1\" ")
            append("xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\" ")
            append("xsi:schemaLocation=\"http://www.topografix.com/GPX/1/1 http://www.topografix.com/GPX/1/1/gpx.xsd\">\n")
            append("  <metadata>\n")
            append("    <name>Field Map Route</name>\n")
            append("  </metadata>\n")
            append(wptBuilder)
            append("  <rte>\n")
            append("    <name>Field Map Route</name>\n")
            append(rteptBuilder)
            append("  </rte>\n")
            append("</gpx>\n")
        }

        val gpxFile = File(cacheDir, "fieldmap_route.gpx")
        gpxFile.writeText(gpxXml, Charsets.UTF_8)

        val uri = FileProvider.getUriForFile(this, "$packageName.fileprovider", gpxFile)
        val shareIntent = Intent(Intent.ACTION_SEND).apply {
            type = "application/gpx+xml"
            putExtra(Intent.EXTRA_STREAM, uri)
            putExtra(Intent.EXTRA_SUBJECT, "Field Map Route")
            addFlags(Intent.FLAG_GRANT_READ_URI_PERMISSION)
        }
        startActivity(Intent.createChooser(shareIntent, "Export GPX"))
    }

    private fun escapeXml(text: String): String {
        return text
            .replace("&", "&amp;")
            .replace("<", "&lt;")
            .replace(">", "&gt;")
            .replace("\"", "&quot;")
            .replace("'", "&apos;")
    }
}

/*  @SuppressLint("MissingPermission")
    private fun enableLocationComponent(map: MapLibreMap, style: Style) {
        val hasPermission = ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED || ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_COARSE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED

        if (!hasPermission) return

        val locationComponent = map.locationComponent
        if (!locationComponent.isLocationComponentActivated) {
            val activationOptions = LocationComponentActivationOptions
                .builder(this, style)
                .useDefaultLocationEngine(true)
                .build()
            locationComponent.activateLocationComponent(activationOptions)
        }

        locationComponent.isLocationComponentEnabled = true
        locationComponent.cameraMode = CameraMode.NONE // Keeps free panning/zooming
        locationComponent.renderMode = RenderMode.COMPASS // Blue dot + directional cone

        val request = LocationEngineRequest.Builder(2000L)
            .setPriority(LocationEngineRequest.PRIORITY_HIGH_ACCURACY)
            .setMaxWaitTime(4000L)
            .build()
        locationComponent.locationEngine?.requestLocationUpdates(request, hudLocationCallback, Looper.getMainLooper())
    }


    private fun centerOnUserLocation(map: MapLibreMap, style: Style) {

        val hasFine = ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED
        val hasCoarse = ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_COARSE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED

        if (hasFine || hasCoarse) {
            statusHud.text = "Perm OK - getting GPS..."
            moveCameraToUserGps(map, style)
        } else {
            statusHud.text = "Requesting GPS permission..."
            pendingMapForStartup = map
            pendingStyleForStartup = style
            startupPermissionLauncher.launch(
                arrayOf(
                    Manifest.permission.ACCESS_FINE_LOCATION,
                    Manifest.permission.ACCESS_COARSE_LOCATION
                )
           )
        }
    }

    @SuppressLint("MissingPermission")
    private fun moveCameraToUserGps(map: MapLibreMap, style: Style) {
        enableLocationComponent(map, style)

        fusedLocationClient.lastLocation.addOnSuccessListener { loc ->
            if (loc != null) {
                updateHud(loc.latitude, loc.longitude, if (loc.hasAltitude()) loc.altitude else null)
                map.cameraPosition = CameraPosition.Builder()
                    .target(LatLng(loc.latitude, loc.longitude))
    f                .zoom(12.0)
                    .build()
            } else {
                // Force hardware GNSS satellite fix (works in Airplane Mode and indoors near windows)
                val cts = CancellationTokenSource()
                fusedLocationClient.getCurrentLocation(
                    Priority.PRIORITY_HIGH_ACCURACY,
                    cts.token
                ).addOnSuccessListener { freshLoc ->
                    if (freshLoc != null) {
                        updateHud(freshLoc.latitude, freshLoc.longitude, if (freshLoc.hasAltitude()) freshLoc.altitude else null)
                        map.cameraPosition = CameraPosition.Builder()
                            .target(LatLng(freshLoc.latitude, freshLoc.longitude))
                            .zoom(12.0)
                            .build()
                    } else {
                        statusHud.text = "Waiting for GPS satellites..."
                    }
                }.addOnFailureListener { e ->
                    statusHud.text = "GPS Error: ${e.message}"
                }
            }
        }
    }

    private fun downloadOfflineVectorRegion(lat: Double, lon: Double) {
        val halfKm = boxSizeKm / 2.0
        val latDelta = halfKm / 111.32
        val lonDelta = halfKm / (111.32 * cos(Math.toRadians(lat)))

        val bounds = LatLngBounds.Builder()
            .include(LatLng(lat + latDelta, lon + lonDelta)) // Northeast
            .include(LatLng(lat - latDelta, lon - lonDelta)) // Southwest
            .build()

        val styleUrl = "https://" + "tiles.openfreemap.org/styles/liberty"
        val pixelRatio = resources.displayMetrics.density

        val definition = OfflineTilePyramidRegionDefinition(
            styleUrl,
            bounds,
            10.0, // minZoom
            14.0, // maxZoom (all trails, creeks, parks, and peak names)
            pixelRatio
        )

        val offlineManager = OfflineManager.getInstance(this)

        // Delete any previous region so storage stays capped to your active 20x20 km area
        offlineManager.listOfflineRegions(object : OfflineManager.ListOfflineRegionsCallback {
            override fun onList(offlineRegions: Array<OfflineRegion>?) {
                offlineRegions?.forEach { region ->
                    region.delete(object : OfflineRegion.OfflineRegionDeleteCallback {
                        override fun onDelete() {}
                        override fun onError(error: String) {}
                    })
                }

                offlineManager.createOfflineRegion(
                    definition,
                    "active_hike_area".toByteArray(),
                    object : OfflineManager.CreateOfflineRegionCallback {
                        override fun onCreate(offlineRegion: OfflineRegion) {
                            offlineRegion.setDownloadState(OfflineRegion.STATE_ACTIVE)
                            offlineRegion.setObserver(object : OfflineRegion.OfflineRegionObserver {
                                override fun onStatusChanged(status: OfflineRegionStatus) {
                                    if (status.isComplete) {
                                        offlineRegion.setDownloadState(OfflineRegion.STATE_INACTIVE)
                                        runOnUiThread {
                                            downloadButton.text = "All Cached!"
                                        }
                                    }
                                }

                                override fun onError(error: OfflineRegionError) {
                                    android.util.Log.e("OfflineMap", "Vector download error: ${error.message}")
                                }

                                override fun mapboxTileCountLimitExceeded(limit: Long) {
                                    android.util.Log.e("OfflineMap", "Tile limit exceeded: $limit")
                                }
                            })
                        }

                        override fun onError(error: String) {
                            android.util.Log.e("OfflineMap", "Create region failed: $error")
                        }
                    }
                )
            }

            override fun onError(error: String) {
                android.util.Log.e("OfflineMap", "List regions failed: $error")
            }
        })
    }

    private fun updateHud(lat: Double, lon: Double, gpsAlt: Double?) {
        val demEle = getTerrariumElevationAt(lat, lon)
        val eleText = when {
            demEle != null -> "${demEle.toInt()} m"
            gpsAlt != null -> "${gpsAlt.toInt()} m (GPS)"
            else -> "-- m"
        }

        statusHud.text = String.format(
            Locale.US,
            "%.5f°, %.5f°   |   Elev: %s",
            lat,
            lon,
            eleText
        )
    }

    private fun getTerrariumElevationAt(lat: Double, lon: Double): Float? {
        val scale = 256.0 * (1 shl zoomLevel)
        val globalX = ((lon + 180.0) / 360.0 * scale).toInt()
        val rad = Math.toRadians(lat)
        val globalY = ((1.0 - ln(tan(rad) + 1.0 / cos(rad)) / PI) / 2.0 * scale).toInt()

        val tx = globalX / 256
        val ty = globalY / 256
        val px = globalX % 256
        val py = globalY % 256

        val key = "${zoomLevel}_${tx}_${ty}"
        var bitmap = hudBitmapCache.get(key)

        if (bitmap == null || bitmap.isRecycled) {
            val tileFile = File(filesDir, "terrarium_tiles/$zoomLevel/${tx}_${ty}.png")
            if (!tileFile.exists()) return null
            bitmap = BitmapFactory.decodeFile(tileFile.absolutePath) ?: return null
            hudBitmapCache.put(key, bitmap)
        }

        val pixel = bitmap.getPixel(px, py)
        val r = Color.red(pixel)
        val g = Color.green(pixel)
        val b = Color.blue(pixel)
        return (r * 256f + g + b / 256f) - 32768f
    }

    private fun onCacheCameraAreaClicked() {
        downloadButton.isEnabled = false
        downloadButton.text = "Caching..."

        mapView.getMapAsync { map ->
            val target = map.cameraPosition.target
            if (target == null) {
                downloadButton.isEnabled = true
                downloadButton.text = "Cache This Area"
                return@getMapAsync
            }

            // Normalize longitude in case the user panned across the International Date Line
            val normLon = ((target.longitude + 180.0) % 360.0 + 360.0) % 360.0 - 180.0
            val clampedLat = target.latitude.coerceIn(-85.0, 85.0)

            downloadAndMoveTo(clampedLat, normLon)
        }

        /*val hasPermission = ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_FINE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED || ContextCompat.checkSelfPermission(
            this, Manifest.permission.ACCESS_COARSE_LOCATION
        ) == PackageManager.PERMISSION_GRANTED

        if (hasPermission) {
            cacheCurrentGpsLocation()
        } else {
            locationPermissionLauncher.launch(
                arrayOf(
                    Manifest.permission.ACCESS_FINE_LOCATION,
                    Manifest.permission.ACCESS_COARSE_LOCATION
                )
            )
        }*/
    }

    @SuppressLint("MissingPermission")
    private fun cacheCurrentGpsLocation() {
        fusedLocationClient.lastLocation
            .addOnSuccessListener { location ->
                if (location != null) {
                    downloadAndMoveTo(location.latitude, location.longitude)
                } else {
                    // lastLocation was null; request a single fresh fix
                    val cts = CancellationTokenSource()
                    fusedLocationClient.getCurrentLocation(
                        Priority.PRIORITY_BALANCED_POWER_ACCURACY,
                        cts.token
                    ).addOnSuccessListener { freshLoc ->
                        if (freshLoc != null) {
                            downloadAndMoveTo(freshLoc.latitude, freshLoc.longitude)
                        } else {
                            downloadButton.isEnabled = true
                            downloadButton.text = "No GPS Fix"
                        }
                    }
                }
            }
            .addOnFailureListener {
                downloadButton.isEnabled = true
                downloadButton.text = "GPS Error"
            }
    }

    private fun isNetworkAvailable(): Boolean {
        val cm = getSystemService(android.net.ConnectivityManager::class.java)
        val network = cm.activeNetwork ?: return false
        val caps = cm.getNetworkCapabilities(network) ?: return false
        return caps.hasCapability(android.net.NetworkCapabilities.NET_CAPABILITY_INTERNET)
    }

    private fun saveLastCachedLocation(lat: Double, lon: Double) {
        getSharedPreferences("fieldmap_prefs", MODE_PRIVATE).edit()
            .putLong("cached_lat_bits", lat.toRawBits())
            .putLong("cached_lon_bits", lon.toRawBits())
            .apply()
    /*getSharedPreferences("fieldmap_prefs", MODE_PRIVATE).edit()
            .putFloat("cached_lat", lat.toFloat())
            .putFloat("cached_lon", lon.toFloat())
            .apply()*/
    }

    private fun getSavedCachedLocation(): Pair<Double, Double>? {
        val prefs = getSharedPreferences("fieldmap_prefs", MODE_PRIVATE)
        if (!prefs.contains("cached_lat_bits")) return null
        return Pair(
            Double.fromBits(prefs.getLong("cached_lat_bits", 0L)),
            Double.fromBits(prefs.getLong("cached_lon_bits", 0L))
        )
        /*if (!prefs.contains("cached_lat")) return null
        return Pair(
            prefs.getFloat("cached_lat", 0f).toDouble(),
            prefs.getFloat("cached_lon", 0f).toDouble()
        )*/
    }

    private fun downloadAndMoveTo(lat: Double, lon: Double) {
        downloadButton.text = "Caching..."
        mapView.getMapAsync { map ->
            val currentStyle = map.style ?: return@getMapAsync
            map.cameraPosition = CameraPosition.Builder()
                .target(LatLng(lat, lon))
                .zoom(12.0)
                .build()

            lifecycleScope.launch {
                try {
                    val contours = withContext(Dispatchers.IO) {
                        val generated = buildContoursAround(lat, lon)
                        File(filesDir, "saved_contours.geojson").writeText(generated.toJson())
                        generated
                    }
                    saveLastCachedLocation(lat, lon)
                    addTerrainAndContoursToMap(currentStyle, contours)
                    updateHud(lat, lon, null)
                    enableLocationComponent(map, currentStyle)

                    // Also download OpenFreeMap trails, creeks, and peak names for offline use
                    downloadButton.text = "Caching Trails..."
                    downloadOfflineVectorRegion(lat, lon)

                    downloadButton.text = "Cached!"
                } catch (e: Exception) {
                    downloadButton.text = "Retry"
                } finally {
                    downloadButton.isEnabled = true
                }
            }
        }
    }



    private suspend fun buildContoursAround(lat: Double, lon: Double): FeatureCollection {
        val halfKm = boxSizeKm / 2.0
        val latDelta = halfKm / 111.32
        val lonDelta = halfKm / (111.32 * cos(Math.toRadians(lat)))

        val minLat = lat - latDelta
        val maxLat = lat + latDelta
        val minLon = lon - lonDelta
        val maxLon = lon + lonDelta

        val minTileX = lonToTileX(minLon, zoomLevel)
        val maxTileX = lonToTileX(maxLon, zoomLevel)
        val minTileY = latToTileY(maxLat, zoomLevel)
        val maxTileY = latToTileY(minLat, zoomLevel)

        val totalTiles = (maxTileX - minTileX + 1) * (maxTileY - minTileY + 1)
        var completedTiles = 0

        val tileSize = 256
        val cols = (maxTileX - minTileX + 1) * tileSize
        val rows = (maxTileY - minTileY + 1) * tileSize
        val elevationGrid = FloatArray(cols * rows)

        val cacheDir = File(filesDir, "terrarium_tiles/$zoomLevel").apply { mkdirs() }

        runOnUiThread {
            downloadButton.isEnabled = false
            downloadButton.text = getString(R.string.downloading_progress, completedTiles, totalTiles)
        }

        for (ty in minTileY..maxTileY) {
            for (tx in minTileX..maxTileX) {
                val tileFile = File(cacheDir, "${tx}_${ty}.png")
                if (!tileFile.exists()) {
                    val host = "s3.amazonaws.com"
                    val bucketPath = "elevation-tiles-prod/terrarium"
                    val tileUrl = "https://$host/$bucketPath/$zoomLevel/$tx/$ty.png"
                    try {
                        URL(tileUrl).openStream().use { input ->
                            FileOutputStream(tileFile).use { output -> input.copyTo(output) }
                        }
                    } catch (e: Exception) {
                        if (tileFile.exists()) {
                            tileFile.delete()
                        }
                        val errorMsg = e.localizedMessage ?: "Network error"
                        runOnUiThread {
                            Toast.makeText(
                                this@MainActivity,
                                getString(R.string.tile_download_failed, errorMsg),
                                Toast.LENGTH_LONG
                            ).show()
                        }
                        throw e
                    }
                }

                val bitmap = BitmapFactory.decodeFile(tileFile.absolutePath)
                if (bitmap == null) {
                    if (tileFile.exists()) {
                        tileFile.delete()
                    }
                    val errorMsg = "Corrupted image file (${tx}_${ty}.png)"
                    runOnUiThread {
                        Toast.makeText(
                            this@MainActivity,
                            getString(R.string.tile_download_failed, errorMsg),
                            Toast.LENGTH_LONG
                        ).show()
                    }
                    throw IOException(errorMsg)
                }

                val pixels = IntArray(tileSize * tileSize)
                bitmap.getPixels(pixels, 0, tileSize, 0, 0, tileSize, tileSize)

                val gridOffsetX = (tx - minTileX) * tileSize
                val gridOffsetY = (ty - minTileY) * tileSize

                for (py in 0 until tileSize) {
                    for (px in 0 until tileSize) {
                        val pixel = pixels[py * tileSize + px]
                        val r = Color.red(pixel)
                        val g = Color.green(pixel)
                        val b = Color.blue(pixel)
                        val elevation = (r * 256f + g + b / 256f) - 32768f

                        val gx = gridOffsetX + px
                        val gy = gridOffsetY + py
                        elevationGrid[gy * cols + gx] = elevation
                    }
                }
                bitmap.recycle()

                completedTiles++
                runOnUiThread {
                    downloadButton.isEnabled = false
                    downloadButton.text = getString(R.string.downloading_progress, completedTiles, totalTiles)
                }
            }
        }

        runOnUiThread {
            downloadButton.isEnabled = false
            downloadButton.text = getString(R.string.calculating_contours_progress, 0)
        }

        return withContext(Dispatchers.Default) {
            generateContourFeatures(
                grid = elevationGrid,
                cols = cols,
                rows = rows,
                minTileX = minTileX,
                minTileY = minTileY,
                zoom = zoomLevel,
                intervalMeters = 50f,
                majorIntervalMeters = 250f,
                onProgress = { progress ->
                    runOnUiThread {
                        downloadButton.isEnabled = false
                        downloadButton.text = getString(R.string.calculating_contours_progress, progress)
                    }
                }
            )
        }
    }

    private fun generateContourFeatures(
        grid: FloatArray,
        cols: Int,
        rows: Int,
        minTileX: Int,
        minTileY: Int,
        zoom: Int,
        intervalMeters: Float,
        majorIntervalMeters: Float,
        onProgress: (Int) -> Unit = {}
    ): FeatureCollection {
        val features = mutableListOf<Feature>()
        val minEle = grid.minOrNull() ?: 0f
        val maxEle = grid.maxOrNull() ?: 2000f
        val relief = maxEle - minEle

        // Use 50m contours in steep alpine terrain (>1000m relief), 20m in gentler terrain
        val effectiveInterval = if (relief > 1000f) 50f else intervalMeters
        val effectiveMajor = if (relief > 1000f) 250f else majorIntervalMeters

        val startLevel = ceil(minEle / effectiveInterval) * effectiveInterval
        val endLevel = floor(maxEle / effectiveInterval) * effectiveInterval

        val totalSteps = if (endLevel >= startLevel) {
            maxOf(1, ((endLevel - startLevel) / effectiveInterval).toInt() + 1)
        } else {
            1
        }
        var completedSteps = 0

        onProgress(0)

        var level = startLevel
        while (level <= endLevel) {
            val isMajor = (level % effectiveMajor == 0f)
            val levelLines = mutableListOf<LineString>()

            for (y in 0 until rows - 1) {
                for (x in 0 until cols - 1) {
                    val v0 = grid[y * cols + x]
                    val v1 = grid[y * cols + (x + 1)]
                    val v2 = grid[(y + 1) * cols + (x + 1)]
                    val v3 = grid[(y + 1) * cols + x]

                    var caseIndex = 0
                    if (v0 >= level) caseIndex = caseIndex or 1
                    if (v1 >= level) caseIndex = caseIndex or 2
                    if (v2 >= level) caseIndex = caseIndex or 4
                    if (v3 >= level) caseIndex = caseIndex or 8

                    if (caseIndex == 0 || caseIndex == 15) continue

                    fun interp(valA: Float, valB: Float): Float =
                        if (abs(valB - valA) < 1e-5f) 0.5f else (level - valA) / (valB - valA)

                    val top = Point.fromLngLat(
                        pixelXToLon(minTileX * 256.0 + x + interp(v0, v1), zoom),
                        pixelYToLat(minTileY * 256.0 + y, zoom)
                    )
                    val right = Point.fromLngLat(
                        pixelXToLon(minTileX * 256.0 + x + 1, zoom),
                        pixelYToLat(minTileY * 256.0 + y + interp(v1, v2), zoom)
                    )
                    val bottom = Point.fromLngLat(
                        pixelXToLon(minTileX * 256.0 + x + interp(v3, v2), zoom),
                        pixelYToLat(minTileY * 256.0 + y + 1, zoom)
                    )
                    val left = Point.fromLngLat(
                        pixelXToLon(minTileX * 256.0 + x, zoom),
                        pixelYToLat(minTileY * 256.0 + y + interp(v0, v3), zoom)
                    )

                    val segments = when (caseIndex) {
                        1, 14 -> listOf(left to top)
                        2, 13 -> listOf(top to right)
                        3, 12 -> listOf(left to right)
                        4, 11 -> listOf(right to bottom)
                        5 -> listOf(left to top, right to bottom)
                        6, 9 -> listOf(top to bottom)
                        7, 8 -> listOf(left to bottom)
                        10 -> listOf(top to right, left to bottom)
                        else -> emptyList()
                    }

                    for ((p1, p2) in segments) {
                        levelLines.add(LineString.fromLngLats(listOf(p1, p2)))
                    }
                }
            }
            if (levelLines.isNotEmpty()) {
                val feature = Feature.fromGeometry(MultiLineString.fromLineStrings(levelLines))
                feature.addNumberProperty("ele", level.toInt())
                feature.addBooleanProperty("is_major", isMajor)
                features.add(feature)
            }
            completedSteps++
            val percent = ((completedSteps * 100) / totalSteps).coerceIn(0, 100)
            onProgress(percent)

            level += effectiveInterval
        }
        return FeatureCollection.fromFeatures(features)
    }

    private fun addTerrainAndContoursToMap(style: Style, contours: FeatureCollection) {
        val host = "s3.amazonaws.com"
        val bucketPath = "elevation-tiles-prod/terrarium"
        /*val demUrl = "https://$host/$bucketPath/{z}/{x}/{y}.png"
        val demTileSet = TileSet("2.1.0", demUrl).apply {
            encoding = "terrarium"
            maxZoom = 15f
        }*/
        val localTileTemplate = "file://${filesDir.absolutePath}/terrarium_tiles/{z}/{x}_{y}.png"

        val demTileSet = TileSet("2.1.0", localTileTemplate).apply {
            encoding = "terrarium"
            minZoom = zoomLevel.toFloat()
            maxZoom = zoomLevel.toFloat()
        }
        style.removeLayer("contour-labels-layer")
        style.removeLayer("contour-lines-layer")
        style.removeLayer("cypress-hillshade")
        style.removeSource("cypress-contours")
        style.removeSource("terrarium-dem")
        style.addSource(RasterDemSource("terrarium-dem", demTileSet, 256))
        style.addLayer(
            HillshadeLayer("cypress-hillshade", "terrarium-dem").withProperties(
                hillshadeExaggeration(0.4f)
            )
        )

        style.addSource(GeoJsonSource("cypress-contours", contours))

        style.addLayer(
            LineLayer("contour-lines-layer", "cypress-contours").withProperties(
                lineColor(
                    switchCase(
                        get("is_major"),
                        color(Color.parseColor("#5D4037")),
                        color(Color.parseColor("#8D6E63"))
                    )
                ),
                lineWidth(
                    switchCase(
                        get("is_major"),
                        literal(1.8f),
                        literal(0.8f)
                    )
                ),
                lineOpacity(0.85f)
            )
        )

        if (isNetworkAvailable()) {
            style.addLayer(
                SymbolLayer("contour-labels-layer", "cypress-contours")
                    .withFilter(eq(get("is_major"), literal(true)))
                    .withProperties(
                        symbolPlacement("line"),
                        textField(concat(toString(get("ele")), literal("m"))),
                        textSize(10f),
                        textFont(arrayOf("Noto Sans Regular")),
                        textColor(Color.parseColor("#3E2723")),
                        textHaloColor(Color.WHITE),
                        textHaloWidth(1.5f)
                    )
            )
        }
    }

    private fun lonToTileX(lon: Double, zoom: Int): Int =
        floor((lon + 180.0) / 360.0 * (1 shl zoom)).toInt()

    private fun latToTileY(lat: Double, zoom: Int): Int {
        val rad = Math.toRadians(lat)
        return floor((1.0 - ln(tan(rad) + 1.0 / cos(rad)) / PI) / 2.0 * (1 shl zoom)).toInt()
    }

    private fun pixelXToLon(pixelX: Double, zoom: Int): Double =
        (pixelX / (256.0 * (1 shl zoom))) * 360.0 - 180.0

    private fun pixelYToLat(pixelY: Double, zoom: Int): Double {
        val n = PI - 2.0 * PI * pixelY / (256.0 * (1 shl zoom))
        return Math.toDegrees(atan(sinh(n)))
    }
*/

/*@Composable
fun CypressParkOfflineMap(
    assetFileName: String = "cypress_park.mbtiles",
    modifier: Modifier = Modifier
) {
    val context = LocalContext.current

    val mbtilesPath = remember(assetFileName) {
        copyAssetToInternalStorage(context, assetFileName)
    }

    val layerIds = remember(mbtilesPath) {
        val ids = readAllVectorLayerIds(mbtilesPath)
        Log.d("CypressParkMap", "MBTiles vector layers: $ids")
        ids
    }

    val vectorSource = remember(mbtilesPath) {
        VectorTileSource(
            id = "cypress-park-vector",
            uri = "mbtiles://$mbtilesPath"
        )
    }

    val mapState = rememberMapState(
        baseStyle = BaseStyle.Empty,
        initialCameraPosition = CameraPosition(
            center = Position(latitude = 49.3960, longitude = -123.2045),
            zoom = 13.0
        )
    ) {
        layerIds.forEach { layerName ->
            val lower = layerName.lowercase()
            when {
                lower.contains("water") -> {
                    FillLayer(
                        id = "fill-$layerName",
                        source = vectorSource,
                        sourceLayer = layerName,
                        color = const(Color(0xFFAAD3DF))
                    )
                }
                lower.contains("park") || lower.contains("land") || lower.contains("forest") || lower.contains("wood") -> {
                    FillLayer(
                        id = "fill-$layerName",
                        source = vectorSource,
                        sourceLayer = layerName,
                        color = const(Color(0xFFD8E8C8))
                    )
                }
                lower.contains("contour") -> {
                    LineLayer(
                        id = "line-$layerName",
                        source = vectorSource,
                        sourceLayer = layerName,
                        color = const(Color(0xFF8B5A2B)),
                        width = const(1.dp)
                    )
                }
                else -> {
                    LineLayer(
                        id = "line-$layerName",
                        source = vectorSource,
                        sourceLayer = layerName,
                        color = const(Color(0xFF4A4A4A)),
                        width = const(1.5.dp)
                    )
                }
            }
        }
    }

    MaplibreMap(
        modifier = modifier.fillMaxSize(),
        state = mapState
    )
}

private fun copyAssetToInternalStorage(context: Context, assetName: String): String {
    val outFile = File(context.filesDir, assetName)
    if (!outFile.exists()) {
        context.assets.open(assetName).use { input ->
            outFile.outputStream().use { output ->
                input.copyTo(output)
            }
        }
    }
    return outFile.absolutePath
}

private fun readAllVectorLayerIds(mbtilesPath: String): List<String> {
    return try {
        SQLiteDatabase.openDatabase(mbtilesPath, null, SQLiteDatabase.OPEN_READONLY).use { db ->
            db.rawQuery("SELECT value FROM metadata WHERE name = 'json'", null).use { cursor ->
                if (cursor.moveToFirst()) {
                    val root = JSONObject(cursor.getString(0))
                    val layers = root.optJSONArray("vector_layers") ?: return emptyList()
                    List(layers.length()) { index ->
                        layers.getJSONObject(index).getString("id")
                    }
                } else {
                    emptyList()
                }
            }
        }
    } catch (e: Exception) {
        Log.e("CypressParkMap", "Failed to read MBTiles metadata", e)
        emptyList()
    }
}*/

/*
    //private lateinit var downloadButton: Button

    //private lateinit var statusHud: TextView

    // Small RAM cache for decoded Terrarium bitmaps so we don't re-decode PNGs every second
    private val hudBitmapCache = object : android.util.LruCache<String, Bitmap>(4) {
        override fun entryRemoved(evicted: Boolean, key: String, oldValue: Bitmap, newValue: Bitmap?) {
            if (!oldValue.isRecycled) oldValue.recycle()
        }
    }

    private val hudLocationCallback = object : LocationEngineCallback<LocationEngineResult> {
        override fun onSuccess(result: LocationEngineResult?) {
            val loc = result?.lastLocation ?: return
            updateHud(loc.latitude, loc.longitude, if (loc.hasAltitude()) loc.altitude else null)
        }

        override fun onFailure(exception: Exception) {
            // Ignore transient GPS ticks
        }
    }

    private val fusedLocationClient by lazy {
        LocationServices.getFusedLocationProviderClient(this)
    }

    private val locationPermissionLauncher = registerForActivityResult(
        ActivityResultContracts.RequestMultiplePermissions()
    ) { permissions ->
        val granted = permissions[Manifest.permission.ACCESS_FINE_LOCATION] == true ||
                permissions[Manifest.permission.ACCESS_COARSE_LOCATION] == true
        if (granted) {
            cacheCurrentGpsLocation()
        } else {
            downloadButton.isEnabled = true
            downloadButton.text = "No GPS Perm"
        }
    }

    private val startupPermissionLauncher = registerForActivityResult(
        ActivityResultContracts.RequestMultiplePermissions()
    ) { permissions ->
        val granted = permissions[Manifest.permission.ACCESS_FINE_LOCATION] == true ||
                permissions[Manifest.permission.ACCESS_COARSE_LOCATION] == true
        val map = pendingMapForStartup
        val style = pendingStyleForStartup
        if (granted && map != null && style != null) {
            moveCameraToUserGps(map, style)
        }
    }

    val openFreeMapUrl = "https://" + "tiles.openfreemap.org/styles/liberty"
    val offlineStyleJson = """{"version":8,"sources":{},"layers":[{"id":"bg","type":"background","paint":{"background-color":"#F5F5F0"}}]}"""


    // Cypress Provincial Park center coordinates
    private val centerLat = 49.3917
    private val centerLon = -123.2125
    private val boxSizeKm = 10.0
    private val zoomLevel = 12

    private var pendingMapForStartup: MapLibreMap? = null
    private var pendingStyleForStartup: Style? = null*/

/*mapView.getMapAsync { map ->
    val styleBuilder = Style.Builder().fromUri(styleUrl)
    map.setStyle(styleBuilder) { style ->
        map.cameraPosition = CameraPosition.Builder()
            .target(LatLng(0.0, 0.0))
            .zoom(1.0)
            .build()
        enableLocationComponent(map, style)
    }
}*/

/*        statusHud = TextView(this).apply {
            text = "Waiting for GPS..."
            setTextColor(Color.WHITE)
            textSize = 13f
            setPadding(32, 18, 32, 18)
            setBackgroundColor(Color.parseColor("#CC1E1E1E"))
        }

        val hudParams = FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.WRAP_CONTENT,
            FrameLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            gravity = Gravity.TOP or Gravity.CENTER_HORIZONTAL
            setMargins(0, 64, 0, 0)
        }
        rootLayout.addView(statusHud, hudParams)

        downloadButton = Button(this).apply {
            text = "Cache Area"
            setOnClickListener {
                onCacheCameraAreaClicked()
            }
        }

        val downloadButton = android.widget.Button(this).apply {
            text = "Cache 10×10 km"
            setOnClickListener {
                val btn = this
                mapView.getMapAsync { map ->
                    val target = map.cameraPosition.target ?: return@getMapAsync
                    val currentStyle = map.style ?: return@getMapAsync

                    btn.isEnabled = false
                    btn.text = "Caching..."

                    lifecycleScope.launch {
                        try {
                            val contours = withContext(Dispatchers.IO) {
                                buildContoursAround(target.latitude, target.longitude)
                            }
                            addTerrainAndContoursToMap(currentStyle, contours) //target.latitude, target.longitude)
                            btn.text = "Cached!"
                        } catch (e: Exception) {
                            btn.text = "Retry"
                        } finally {
                            btn.isEnabled = true
                        }
                    }
                }
            }
        }

        val params = android.widget.FrameLayout.LayoutParams(
            android.widget.FrameLayout.LayoutParams.WRAP_CONTENT,
            android.widget.FrameLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            gravity = android.view.Gravity.BOTTOM or android.view.Gravity.END
            setMargins(0, 0, 48, 64) // Bottom-right padding
        }

        rootLayout.addView(downloadButton, params)

        val myLocButton = Button(this).apply {
            text = "⌖"
            textSize = 18f
            setOnClickListener {
                if (ContextCompat.checkSelfPermission(
                        this@MainActivity, Manifest.permission.ACCESS_FINE_LOCATION
                    ) == PackageManager.PERMISSION_GRANTED
                ) {
                    fusedLocationClient.lastLocation.addOnSuccessListener { loc ->
                        if (loc != null) {
                            mapView.getMapAsync { map ->
                                map.cameraPosition = CameraPosition.Builder()
                                    .target(LatLng(loc.latitude, loc.longitude))
                                    .zoom(12.0)
                                    .build()
                            }
                        }
                    }
                }
            }
        }

        val myLocParams = FrameLayout.LayoutParams(
            FrameLayout.LayoutParams.WRAP_CONTENT,
            FrameLayout.LayoutParams.WRAP_CONTENT
        ).apply {
            gravity = Gravity.BOTTOM or Gravity.END
            setMargins(0, 0, 48, 210) // Stacked cleanly above CACHE THIS AREA
        }
        rootLayout.addView(myLocButton, myLocParams)

        setContentView(rootLayout)

        mapView.getMapAsync { map ->
            val styleUrl = "https://" + "tiles.openfreemap.org/styles/liberty"
            val offlineStyleJson = """{"version":8,"sources":{},"layers":[{"id":"bg","type":"background","paint":{"background-color":"#F5F5F0"}}]}"""
            val hasSavedOfflineArea = getSavedCachedLocation() != null

            val styleBuilder = if (isNetworkAvailable() || hasSavedOfflineArea) {
                Style.Builder().fromUri(styleUrl)
            } else {
                Style.Builder().fromJson(offlineStyleJson)
            }

            map.setStyle(styleBuilder) { style ->
                // 1. Restore saved offline area & contours on reboot (0 network calls)
                val savedArea = getSavedCachedLocation()
                if (savedArea != null) {
                    enableLocationComponent(map, style)
                } else {
                    centerOnUserLocation(map, style)
                }
                if (savedArea != null) {
                    map.cameraPosition = CameraPosition.Builder()
                        .target(LatLng(savedArea.first, savedArea.second))
                        .zoom(12.0)
                        .build()

                    lifecycleScope.launch {
                        val contours = withContext(Dispatchers.IO) {
                            buildContoursAround(savedArea.first, savedArea.second)
                        }
                        addTerrainAndContoursToMap(style, contours)
                    }
                }

                // 2. Request permission if needed, or center on live GPS (with fresh-fix fallback)
                centerOnUserLocation(map, style)
            }
        }

        mapView.getMapAsync { map ->
            //val styleUrl = "https://" + "demotiles.maplibre.org/style.json"
            val styleUrl = "https://" + "tiles.openfreemap.org/styles/liberty"
            val hasSavedOfflineArea = getSavedCachedLocation() != null
            val styleBuilder = if (isNetworkAvailable() || hasSavedOfflineArea) {
                Style.Builder().fromUri(openFreeMapUrl)
            } else {
                Style.Builder().fromJson(offlineStyleJson)
            }
            map.setStyle(styleBuilder) { style -> //styleUrl) { style ->
                enableLocationComponent(map, style)

                if (ContextCompat.checkSelfPermission(
                        this, Manifest.permission.ACCESS_FINE_LOCATION
                    ) == PackageManager.PERMISSION_GRANTED
                ) {
                    fusedLocationClient.lastLocation.addOnSuccessListener { loc ->
                        if (loc != null) {
                            map.cameraPosition = CameraPosition.Builder()
                                .target(LatLng(loc.latitude, loc.longitude))
                                .zoom(12.0)
                                .build()
                        }
                    }
                }

                // 2. If we already cached an area before rebooting, reload it straight from disk (0 network calls)
                val savedArea = getSavedCachedLocation()
                if (savedArea != null) {
                    map.cameraPosition = CameraPosition.Builder()
                        .target(LatLng(savedArea.first, savedArea.second))
                        .zoom(12.0)
                        .build()

                    /*lifecycleScope.launch {
                        val contours = withContext(Dispatchers.IO) {
                            buildContoursAround(savedArea.first, savedArea.second)
                        }
                        addTerrainAndContoursToMap(style, contours)
                    }*/
                }

                // 3. Also update camera to live GPS if available
                if (ContextCompat.checkSelfPermission(
                        this, Manifest.permission.ACCESS_FINE_LOCATION
                    ) == PackageManager.PERMISSION_GRANTED
                ) {
                    fusedLocationClient.lastLocation.addOnSuccessListener { loc ->
                        if (loc != null) {
                            map.cameraPosition = CameraPosition.Builder()
                                .target(LatLng(loc.latitude, loc.longitude))
                                .zoom(12.0)
                                .build()
                        }
                    }
                }

                /*map.cameraPosition = CameraPosition.Builder()
                    .target(LatLng(0.0, 0.0)) //centerLat, centerLon))
                    .zoom(1.0)//12.0)
                    .build()*/

                lifecycleScope.launch {
                    val contourGeoJson = withContext(Dispatchers.IO) {
                        buildContoursAround(centerLat, centerLon)
                    }
                    addTerrainAndContoursToMap(style, contourGeoJson)
                }
            }
        }*/

/*private fun downloadTerrainAndBuildContours(lat: Double, lon: Double): FeatureCollection {
    val halfKm = boxSizeKm / 2.0
    val latDelta = halfKm / 111.32
    val lonDelta = halfKm / (111.32 * cos(Math.toRadians(lat))) //centerLat)))

    val minLat = lat - latDelta //centerLat - latDelta
    val maxLat = lat + latDelta //centerLat + latDelta
    val minLon = lon - lonDelta //centerLon - lonDelta
    val maxLon = lon + lonDelta //centerLon + lonDelta

    val minTileX = lonToTileX(minLon, zoomLevel)
    val maxTileX = lonToTileX(maxLon, zoomLevel)
    val minTileY = latToTileY(maxLat, zoomLevel)
    val maxTileY = latToTileY(minLat, zoomLevel)

    val tileSize = 256
    val cols = (maxTileX - minTileX + 1) * tileSize
    val rows = (maxTileY - minTileY + 1) * tileSize
    val elevationGrid = FloatArray(cols * rows)

    val cacheDir = File(filesDir, "terrarium_tiles/$zoomLevel").apply { mkdirs() }

    for (ty in minTileY..maxTileY) {
        for (tx in minTileX..maxTileX) {
            val tileFile = File(cacheDir, "${tx}_${ty}.png")
            if (!tileFile.exists()) {
                val host = "s3.amazonaws.com"
                val bucketPath = "elevation-tiles-prod/terrarium"
                val tileUrl = "https://$host/$bucketPath/$zoomLevel/$tx/$ty.png"
                URL(tileUrl).openStream().use { input ->
                    FileOutputStream(tileFile).use { output -> input.copyTo(output) }
                }
            }

            val bitmap = BitmapFactory.decodeFile(tileFile.absolutePath) ?: continue
            val pixels = IntArray(tileSize * tileSize)
            bitmap.getPixels(pixels, 0, tileSize, 0, 0, tileSize, tileSize)

            val gridOffsetX = (tx - minTileX) * tileSize
            val gridOffsetY = (ty - minTileY) * tileSize

            for (py in 0 until tileSize) {
                for (px in 0 until tileSize) {
                    val pixel = pixels[py * tileSize + px]
                    val r = Color.red(pixel)
                    val g = Color.green(pixel)
                    val b = Color.blue(pixel)
                    val elevation = (r * 256f + g + b / 256f) - 32768f

                    val gx = gridOffsetX + px
                    val gy = gridOffsetY + py
                    elevationGrid[gy * cols + gx] = elevation
                }
            }
            bitmap.recycle()
        }
    }

    return generateContourFeatures(
        grid = elevationGrid,
        cols = cols,
        rows = rows,
        minTileX = minTileX,
        minTileY = minTileY,
        zoom = zoomLevel,
        intervalMeters = 50f,
        majorIntervalMeters = 250f
    )
}*/

/*private fun addTerrainAndContoursToMap(style: Style, lat: Double, lon: Double) {
    val localTileTemplate = "file://${filesDir.absolutePath}/terrarium_tiles/{z}/{x}_{y}.png"

    val demTileSet = TileSet("2.1.0", localTileTemplate).apply {
        encoding = "terrarium"
        minZoom = zoomLevel.toFloat()
        maxZoom = zoomLevel.toFloat()
    }

    style.removeLayer("contour-labels-layer")
    style.removeLayer("contour-lines-layer")
    style.removeLayer("cypress-hillshade")
    style.removeSource("cypress-contours")
    style.removeSource("terrarium-dem")

    style.addSource(RasterDemSource("terrarium-dem", demTileSet, 256))
    style.addLayer(
        HillshadeLayer("cypress-hillshade", "terrarium-dem").withProperties(
            hillshadeExaggeration(0.4f)
        )
    )

    // 1. Locate the saved GeoJSON file matching the coordinates and settings
    val contourDir = File(filesDir, "contours")
    val fileName = "contours_${"%.4f".format(lat)}_${"%.4f".format(lon)}_${boxSizeKm}km_z$zoomLevel.geojson"
    val contourFile = getContourFile(lat, lon) //File(contourDir, fileName)

    // 2. Load the GeoJsonSource directly from the file URI if it exists
    if (contourFile.exists()) {
        //style.addSource(GeoJsonSource("cypress-contours", contourFile.toURI()))

        val geoJsonText = contourFile.readText()
        android.util.Log.d("Contours", "Loading ${contourFile.name} (${geoJsonText.length} chars)")

        val source = GeoJsonSource("cypress-contours")
        source.setGeoJson(geoJsonText)
        style.addSource(source)

        style.addLayer(
            LineLayer("contour-lines-layer", "cypress-contours").withProperties(
                lineColor(
                    switchCase(
                        get("is_major"),
                        color(Color.parseColor("#5D4037")),
                        color(Color.parseColor("#8D6E63"))
                    )
                ),
                lineWidth(
                    switchCase(
                        get("is_major"),
                        literal(1.8f),
                        literal(0.8f)
                    )
                ),
                lineOpacity(0.85f)
            )
        )

        if (isNetworkAvailable()) {
            style.addLayer(
                SymbolLayer("contour-labels-layer", "cypress-contours")
                    .withFilter(eq(get("is_major"), literal(true)))
                    .withProperties(
                        symbolPlacement("line"),
                        textField(concat(toString(get("ele")), literal("m"))),
                        textSize(10f),
                        textFont(arrayOf("Noto Sans Regular")),
                        textColor(Color.parseColor("#3E2723")),
                        textHaloColor(Color.WHITE),
                        textHaloWidth(1.5f)
                    )
            )
        }
    } else {
        android.util.Log.e("Contours", "File missing: ${contourFile.absolutePath}")
    }
}*/

/*private fun addTerrainAndContoursToMap(style: Style, contours: FeatureCollection) {
    val host = "s3.amazonaws.com"
    val bucketPath = "elevation-tiles-prod/terrarium"
    /*val demUrl = "https://$host/$bucketPath/{z}/{x}/{y}.png"
    val demTileSet = TileSet("2.1.0", demUrl).apply {
        encoding = "terrarium"
        maxZoom = 15f
    }*/
    val localTileTemplate = "file://${filesDir.absolutePath}/terrarium_tiles/{z}/{x}_{y}.png"

    val demTileSet = TileSet("2.1.0", localTileTemplate).apply {
        encoding = "terrarium"
        minZoom = zoomLevel.toFloat()
        maxZoom = zoomLevel.toFloat()
    }
    style.removeLayer("contour-labels-layer")
    style.removeLayer("contour-lines-layer")
    style.removeLayer("cypress-hillshade")
    style.removeSource("cypress-contours")
    style.removeSource("terrarium-dem")
    style.addSource(RasterDemSource("terrarium-dem", demTileSet, 256))
    style.addLayer(
        HillshadeLayer("cypress-hillshade", "terrarium-dem").withProperties(
            hillshadeExaggeration(0.4f)
        )
    )

    style.addSource(GeoJsonSource("cypress-contours", contours))

    style.addLayer(
        LineLayer("contour-lines-layer", "cypress-contours").withProperties(
            lineColor(
                switchCase(
                    get("is_major"),
                    color(Color.parseColor("#5D4037")),
                    color(Color.parseColor("#8D6E63"))
                )
            ),
            lineWidth(
                switchCase(
                    get("is_major"),
                    literal(1.8f),
                    literal(0.8f)
                )
            ),
            lineOpacity(0.85f)
        )
    )

    if (isNetworkAvailable()) {
        style.addLayer(
            SymbolLayer("contour-labels-layer", "cypress-contours")
                .withFilter(eq(get("is_major"), literal(true)))
                .withProperties(
                    symbolPlacement("line"),
                    textField(concat(toString(get("ele")), literal("m"))),
                    textSize(10f),
                    textFont(arrayOf("Noto Sans Regular")),
                    textColor(Color.parseColor("#3E2723")),
                    textHaloColor(Color.WHITE),
                    textHaloWidth(1.5f)
                )
        )
    }
}*/
